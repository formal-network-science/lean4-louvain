module

public import Louvain.Passes
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Cast

/-! # Computing the first phase

The runs of the first phase on a network whose weights are natural numbers, by a computation that
the kernel can carry out: all the results of considering a list of nodes, for every breaking
rule. -/

@[expose] public section

open Finset Function

namespace Louvain

variable {n : ℕ}

/-- The network on `Fin n` with the weights `w`, which are natural numbers. -/
def natNetwork (w : Fin n → Fin n → ℕ) (hw : ∀ i j, w i j = w j i) : Network (Fin n) where
  weight i j := w i j
  symm i j := by rw [hw]
  nonneg i j := Nat.cast_nonneg _

namespace Compute

variable (w : Fin n → Fin n → ℕ) (k : Fin n → ℕ) (M : ℕ)

/-- The label of the node `i` in a list of labels. -/
def label (L : List ℕ) (i : Fin n) : ℕ := L.getD i 0

/-- The weight of the links from `i` to the other nodes with the label `l`. -/
def link (L : List ℕ) (i : Fin n) (l : ℕ) : ℕ :=
  ((List.finRange n).map fun j => if j ≠ i ∧ label L j = l then w i j else 0).sum

/-- The sum of the degrees of the nodes other than `i` with the label `l`. -/
def tot (L : List ℕ) (i : Fin n) (l : ℕ) : ℕ :=
  ((List.finRange n).map fun j => if j ≠ i ∧ label L j = l then k j else 0).sum

/-- Whether the community `l` attracts `i` at most as much as the community `l'` does. -/
def le (L : List ℕ) (i : Fin n) (l l' : ℕ) : Bool :=
  M * link w L i l + k i * tot k L i l' ≤ M * link w L i l' + k i * tot k L i l

/-- The labels of the neighbours of `i`, each once. -/
def labels (L : List ℕ) (i : Fin n) : List ℕ :=
  (((List.finRange n).filter fun j => j ≠ i ∧ 0 < w i j).map (label L)).dedup

/-- The results of considering the node `i`, one for each choice of the breaking rule. -/
def next (L : List ℕ) (i : Fin n) : List (List ℕ) :=
  let N := labels w L i
  if N.all fun l => le w k M L i l (label L i) then [L]
  else (N.filter fun l => (!le w k M L i l (label L i)) && N.all fun l' => le w k M L i l' l).map
    fun l => L.set i l

/-- The results of considering the nodes of a list one after the other. -/
def runs : List (Fin n) → List ℕ → List (List ℕ)
  | [], L => [L]
  | i :: σ, L => (next w k M L i).flatMap (runs σ)

/-- The results of considering the nodes of a list one after the other, from any of the labellings
of a list: the same results as those of `runs`, each once. -/
def states : List (Fin n) → List (List ℕ) → List (List ℕ)
  | [], S => S
  | i :: σ, S => states σ (S.flatMap fun L => next w k M L i).dedup

theorem mem_states {σ : List (Fin n)} {S : List (List ℕ)} {L L' : List ℕ} (hL : L ∈ S)
    (h : L' ∈ runs w k M σ L) : L' ∈ states w k M σ S := by
  induction σ generalizing S L with
  | nil => rw [List.mem_singleton.1 h]; exact hL
  | cons i σ ih =>
    obtain ⟨L₁, h1, h2⟩ := List.mem_flatMap.1 h
    exact ih (List.mem_dedup.2 (List.mem_flatMap.2 ⟨L, hL, h1⟩)) h2

/-- A list of labellings that is closed under the steps of the first phase holds every result. -/
theorem mem_of_closed {S : List (List ℕ)} (hS : ∀ L ∈ S, ∀ i, ∀ L' ∈ next w k M L i, L' ∈ S)
    {σ : List (Fin n)} {L L' : List ℕ} (hL : L ∈ S) (h : L' ∈ runs w k M σ L) : L' ∈ S := by
  induction σ generalizing L with
  | nil => rw [List.mem_singleton.1 h]; exact hL
  | cons i σ ih =>
    obtain ⟨L₁, h1, h2⟩ := List.mem_flatMap.1 h
    exact ih (hS L hL i L₁ h1) h2

/-- The result of a list of nodes for one breaking rule: the last of the best communities. -/
def runLast : List (Fin n) → List ℕ → Option (List ℕ)
  | [], L => some L
  | i :: σ, L => (next w k M L i).getLast?.bind (runLast σ)

theorem mem_runs_of_runLast {σ : List (Fin n)} {L L' : List ℕ}
    (h : runLast w k M σ L = some L') : L' ∈ runs w k M σ L := by
  induction σ generalizing L with
  | nil => simpa [runLast, runs, eq_comm] using h
  | cons i σ ih =>
    obtain ⟨L₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_flatMap.2 ⟨L₁, List.mem_of_getLast? h1, ih h2⟩

/-- Whether no move to the community of a neighbour improves the modularity. -/
def isMax (L : List ℕ) : Bool :=
  (List.finRange n).all fun i => (labels w L i).all fun l => le w k M L i l (label L i)

end Compute

section

open Compute

variable {w : Fin n → Fin n → ℕ} {hw : ∀ i j, w i j = w j i} {k : Fin n → ℕ} {M : ℕ}

theorem gain_natNetwork_nonpos (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    (L : List ℕ) (i : Fin n) (l l' : ℕ) :
    gain (natNetwork w hw) (label L) i l ≤ gain (natNetwork w hw) (label L) i l' ↔
      le w k M L i l l' = true := by
  classical
  have hdeg : ∀ i, (natNetwork w hw).degree i = k i := fun i => by
    simp [Network.degree, natNetwork, hk]
  have h2m : 2 * (natNetwork w hw).totalWeight = M := by
    rw [Network.two_mul_totalWeight]; simp [hdeg, hM]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hpos
  have hp : ∀ l, pull (natNetwork w hw) (label L) i l
      = link w L i l - k i * tot k L i l / M := by
    intro l
    have h1 : (link w L i l : ℝ) = ∑ j, if j ≠ i ∧ label L j = l then (w i j : ℝ) else 0 := by
      rw [link, ← Fin.sum_univ_def]; push_cast; rfl
    have h2 : (tot k L i l : ℝ) = ∑ j, if j ≠ i ∧ label L j = l then (k j : ℝ) else 0 := by
      rw [tot, ← Fin.sum_univ_def]; push_cast; rfl
    rw [h1, h2, pull, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [excess, hdeg, hdeg, h2m]; rfl
    · simp
  have hm : 0 < 1 / (natNetwork w hw).totalWeight := by
    have : 0 < (natNetwork w hw).totalWeight := by linarith
    positivity
  rw [gain_eq_pull, gain_eq_pull, mul_le_mul_iff_right₀ hm, sub_le_sub_iff_right, hp, hp, le,
    decide_eq_true_iff, ← Nat.cast_le (α := ℝ)]
  push_cast
  rw [sub_le_sub_iff, ← mul_le_mul_iff_right₀ hMpos]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- The modularity as a quotient of integers. -/
theorem modularity_natNetwork (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {ι : Type*} [DecidableEq ι] (c : Fin n → ι) : modularity (natNetwork w hw) c
      = (M * ((∑ i, ∑ j, if c i = c j then w i j else 0 : ℕ) : ℝ)
        - ((∑ i, ∑ j, if c i = c j then k i * k j else 0 : ℕ) : ℝ)) / M ^ 2 := by
  have hdeg : ∀ i, (natNetwork w hw).degree i = k i := fun i => by
    simp [Network.degree, natNetwork, hk]
  have h2m : 2 * (natNetwork w hw).totalWeight = M := by
    rw [Network.two_mul_totalWeight]; simp [hdeg, hM]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hpos
  rw [modularity, h2m, eq_div_iff (by positivity)]
  push_cast
  rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hdeg, hdeg]
  by_cases hc : c i = c j
  · simp only [hc, ite_true, natNetwork]; field_simp
  · simp [hc]

/-- The modularities of two partitions compare as natural numbers do. -/
theorem modularity_natNetwork_le (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {c : Fin n → ι} {d : Fin n → κ}
    (h : M * (∑ i, ∑ j, if c i = c j then w i j else 0)
        + (∑ i, ∑ j, if d i = d j then k i * k j else 0)
      ≤ M * (∑ i, ∑ j, if d i = d j then w i j else 0)
        + ∑ i, ∑ j, if c i = c j then k i * k j else 0) :
    modularity (natNetwork w hw) c ≤ modularity (natNetwork w hw) d := by
  rw [modularity_natNetwork hk hM hpos, modularity_natNetwork hk hM hpos]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h'
  linarith

theorem consider_natNetwork_iff (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {L : List ℕ} (hL : L.length = n) {i : Fin n} {c : Fin n → ℕ} :
    Consider (natNetwork w hw) (label L) i c ↔
      ∃ L' ∈ next w k M L i, L'.length = n ∧ c = label L' := by
  classical
  have hle := gain_natNetwork_nonpos (hw := hw) hk hM hpos L i
  have hN : ∀ l, l ∈ labels w L i ↔ ∃ j, (natNetwork w hw).Neighbour i j ∧ label L j = l := by
    intro l
    simp [labels, Network.Neighbour, natNetwork]
  have h0 : ∀ l, gain (natNetwork w hw) (label L) i l ≤ 0 ↔ le w k M L i l (label L i) = true := by
    intro l
    rw [← hle, gain_self]
  have hset : ∀ (inst : DecidableEq (Fin n)) (l : ℕ),
      @update _ _ inst (label L) i l = label (L.set i l) := by
    intro _ l
    ext j
    rw [update_apply]
    simp only [label, List.getD_eq_getElem?_getD, List.getElem?_set, Fin.ext_iff, eq_comm]
    split_ifs with h1 h2
    · simp
    · exact absurd i.2 (by rw [hL] at h2; exact h2)
    · rfl
  by_cases hall : ∀ l ∈ labels w L i, le w k M L i l (label L i) = true
  · have hnext : next w k M L i = [L] := by
      simp only [next, List.all_eq_true]
      rw [ite_eq_left hall]
    rw [hnext]
    constructor
    · intro h
      cases h with
      | move j hj pos _ =>
        exact absurd ((h0 _).2 (hall _ ((hN _).2 ⟨j, hj, rfl⟩))) (not_le.2 pos)
      | stay _ => exact ⟨L, by simp, hL, rfl⟩
    · rintro ⟨L', hL', -, rfl⟩
      obtain rfl := List.mem_singleton.1 hL'
      exact .stay fun j hj => (h0 _).2 (hall _ ((hN _).2 ⟨j, hj, rfl⟩))
  · have hnext : ∀ L', L' ∈ next w k M L i ↔ ∃ l ∈ labels w L i,
        ¬ le w k M L i l (label L i) = true ∧ (∀ l' ∈ labels w L i, le w k M L i l' l = true) ∧
          L.set i l = L' := by
      intro L'
      simp only [next, List.all_eq_true]
      rw [ite_eq_right hall]
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, Bool.not_eq_true, and_assoc]
    constructor
    · intro h
      cases h with
      | move j hj pos max =>
        refine ⟨L.set i (label L j), (hnext _).2 ⟨_, (hN _).2 ⟨j, hj, rfl⟩, ?_, ?_, rfl⟩,
          by simpa using hL, hset _ _⟩
        · rw [← h0]; exact not_le.2 pos
        · intro l' hl'
          obtain ⟨j', hj', rfl⟩ := (hN _).1 hl'
          exact (hle _ _).1 (max j' hj')
      | stay hs =>
        refine absurd (fun l hl => ?_) hall
        obtain ⟨j, hj, rfl⟩ := (hN _).1 hl
        exact (h0 _).1 (hs j hj)
    · rintro ⟨L', hL', -, rfl⟩
      obtain ⟨l, hl, hpos', hmax, rfl⟩ := (hnext _).1 hL'
      obtain ⟨j, hj, rfl⟩ := (hN _).1 hl
      have := Consider.move (G := natNetwork w hw) (c := label L) (i := i) j hj
        (by rw [← h0] at hpos'; exact not_le.1 hpos')
        (fun j' hj' => (hle _ _).2 (hmax _ ((hN _).2 ⟨j', hj', rfl⟩)))
      rwa [hset] at this

/-- The computation gives the results of considering the nodes of a list, for every breaking
rule, and nothing else. -/
theorem run_natNetwork_iff (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {σ : List (Fin n)} {L : List ℕ} (hL : L.length = n) {c : Fin n → ℕ} :
    Run (natNetwork w hw) σ (label L) c ↔ ∃ L' ∈ runs w k M σ L, L'.length = n ∧ c = label L' := by
  induction σ generalizing L with
  | nil =>
    simp only [runs, List.mem_singleton]
    constructor
    · intro h; cases h; exact ⟨L, rfl, hL, rfl⟩
    · rintro ⟨L', rfl, -, rfl⟩; exact .nil _
  | cons i σ ih =>
    simp only [runs, List.mem_flatMap]
    constructor
    · intro h
      cases h with
      | cons h h' =>
        obtain ⟨L₁, h1, hL₁, rfl⟩ := (consider_natNetwork_iff hk hM hpos hL).1 h
        obtain ⟨L₂, h2, hL₂, rfl⟩ := (ih hL₁).1 h'
        exact ⟨L₂, ⟨L₁, h1, h2⟩, hL₂, rfl⟩
    · rintro ⟨L₂, ⟨L₁, h1, h2⟩, hL₂, rfl⟩
      have hL₁ : L₁.length = n := by
        simp only [next] at h1
        split_ifs at h1
        · rw [List.mem_singleton.1 h1, hL]
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
          simpa using hL
      exact .cons ((consider_natNetwork_iff hk hM hpos hL).2 ⟨L₁, h1, hL₁, rfl⟩)
        ((ih hL₁).2 ⟨L₂, h2, hL₂, rfl⟩)

theorem isLocalMax_natNetwork_iff (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {L : List ℕ} : IsLocalMax (natNetwork w hw) (label L) ↔ isMax w k M L = true := by
  have h0 : ∀ i l, gain (natNetwork w hw) (label L) i l ≤ 0 ↔
      le w k M L i l (label L i) = true := by
    intro i l
    rw [← gain_natNetwork_nonpos (hw := hw) hk hM hpos L i, gain_self]
  simp only [isMax, List.all_eq_true, List.mem_finRange, true_implies, labels, List.mem_dedup,
    List.mem_map, List.mem_filter, decide_eq_true_eq, true_and, IsLocalMax]
  constructor
  · rintro h i l ⟨j, hj, rfl⟩
    exact (h0 _ _).1 (h i j ⟨hj.1, by simpa [natNetwork] using hj.2⟩)
  · intro h i j hj
    exact (h0 _ _).2 (h i _ ⟨j, ⟨hj.1, by simpa [natNetwork] using hj.2⟩, rfl⟩)

end

section Relabel

variable {V ι κ : Type*} [Fintype V] {G : Network V} {f : ι → κ}

theorem gain_comp (hf : Injective f) (c : V → ι) (i : V) (l : ι) :
    gain G (f ∘ c) i (f l) = gain G c i l := by
  simpa using IsIso.gain (G := G) (H := G) (e := Equiv.refl V) (fun _ _ => rfl) hf c i l

theorem isLocalMax_comp (hf : Injective f) {c : V → ι} : IsLocalMax G (f ∘ c) ↔ IsLocalMax G c := by
  simp only [IsLocalMax, comp_apply, gain_comp hf]

/-- The names of the communities do not matter: a run from renamed communities is a renamed run. -/
theorem Run.of_comp (hf : Injective f) {σ : List V} {c : V → ι} {d : V → κ}
    (h : Run G σ (f ∘ c) d) : ∃ c', d = f ∘ c' ∧ Run G σ c c' := by
  classical
  generalize hd : f ∘ c = d₀ at h
  induction h generalizing c with
  | nil _ => exact ⟨c, hd.symm, .nil c⟩
  | @cons i l _ d₁ _ h _ ih =>
    subst hd
    cases h with
    | move j hj pos max =>
      simp only [comp_apply, gain_comp hf] at pos max
      obtain ⟨c', hc', hr⟩ := ih (c := update c i (c j)) (by
        ext x; simp only [comp_apply, update_apply]; split_ifs <;> rfl)
      refine ⟨c', hc', .cons ?_ hr⟩
      convert Consider.move j hj pos max
    | stay hs =>
      simp only [comp_apply, gain_comp hf] at hs
      obtain ⟨c', hc', hr⟩ := ih rfl
      exact ⟨c', hc', .cons (.stay hs) hr⟩

theorem Run.comp (hf : Injective f) {σ : List V} {c c' : V → ι} (h : Run G σ c c') :
    Run G σ (f ∘ c) (f ∘ c') := by
  simpa using IsIso.run (G := G) (H := G) (e := Equiv.refl V) (fun _ _ => rfl) hf h

end Relabel

section FirstPhase

open Compute

variable {w : Fin n → Fin n → ℕ} {hw : ∀ i j, w i j = w j i} {k : Fin n → ℕ} {M : ℕ}

theorem label_range : label (List.range n) = (Fin.val : Fin n → ℕ) := by
  ext i
  simp [label]

/-- The computation of the first phase: a result of some sweeps that is a local maximum. -/
theorem firstPhase_of_mem_runs (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {σ : List (Fin n)} {L : List ℕ} (t : ℕ)
    (hrun : L ∈ runs w k M (List.replicate t σ).flatten (List.range n)) (hlen : L.length = n)
    (hmax : isMax w k M L = true) {c : Fin n → Fin n} (hc : ∀ i, (c i : ℕ) = label L i) :
    FirstPhase (natNetwork w hw) σ c := by
  have hcL : label L = Fin.val ∘ c := funext fun i => (hc i).symm
  have h1 : Run (natNetwork w hw) (List.replicate t σ).flatten (label (List.range n)) (label L) :=
    (run_natNetwork_iff hk hM hpos (by simp)).2 ⟨L, hrun, hlen, rfl⟩
  have h2 : IsLocalMax (natNetwork w hw) (label L) := (isLocalMax_natNetwork_iff hk hM hpos).2 hmax
  rw [label_range, hcL] at h1
  rw [hcL] at h2
  obtain ⟨c', hc', hr⟩ := Run.of_comp Fin.val_injective (c := id) h1
  obtain rfl : c = c' := Fin.val_injective.comp_left hc'
  exact ⟨t, hr, (isLocalMax_comp Fin.val_injective).1 h2⟩

/-- When every result of `t` sweeps is a local maximum, these are the only results of the first
phase. -/
theorem FirstPhase.mem_runs_sweeps (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {σ : List (Fin n)} (t : ℕ)
    (hmax : ∀ L ∈ runs w k M (List.replicate t σ).flatten (List.range n), isMax w k M L = true)
    {c : Fin n → Fin n} (h : FirstPhase (natNetwork w hw) σ c) :
    ∃ L ∈ runs w k M (List.replicate t σ).flatten (List.range n), Fin.val ∘ c = label L := by
  have key : ∀ d, Run (natNetwork w hw) (List.replicate t σ).flatten id d →
      ∃ L ∈ runs w k M (List.replicate t σ).flatten (List.range n), Fin.val ∘ d = label L := by
    intro d hd
    have hr : Run (natNetwork w hw) (List.replicate t σ).flatten (label (List.range n))
        (Fin.val ∘ d) := by
      rw [label_range]
      exact hd.comp (f := (Fin.val : Fin n → ℕ)) Fin.val_injective
    obtain ⟨L, hL, -, h⟩ := (run_natNetwork_iff hk hM hpos (by simp)).1 hr
    exact ⟨L, hL, h⟩
  obtain ⟨s, hr, hm⟩ := h
  rcases le_total s t with hst | hst
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
    obtain ⟨d, hd⟩ := exists_run (G := natNetwork w hw) (List.replicate r σ).flatten c
    obtain rfl := hm.run_eq hd
    exact key _ (by rw [List.replicate_add, List.flatten_append, run_append]; exact ⟨_, hr, hd⟩)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [List.replicate_add, List.flatten_append, run_append] at hr
    obtain ⟨d, h1, h2⟩ := hr
    obtain ⟨L, hL, hd⟩ := key d h1
    have hdm : IsLocalMax (natNetwork w hw) d := by
      rw [← isLocalMax_comp (f := (Fin.val : Fin n → ℕ)) Fin.val_injective, hd]
      exact (isLocalMax_natNetwork_iff hk hM hpos).2 (hmax L hL)
    rw [hdm.run_eq h2]
    exact ⟨L, hL, hd⟩

/-- When every result of one sweep is a local maximum, these are the only results of the first
phase. -/
theorem FirstPhase.mem_runs (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {σ : List (Fin n)} (hmax : ∀ L ∈ runs w k M σ (List.range n), isMax w k M L = true)
    {c : Fin n → Fin n} (h : FirstPhase (natNetwork w hw) σ c) :
    ∃ L ∈ runs w k M σ (List.range n), Fin.val ∘ c = label L := by
  simpa using h.mem_runs_sweeps hk hM hpos 1 (by simpa using hmax)

/-- In every order and for every breaking rule, a result of the first phase is a local maximum that
belongs to any list of labellings that holds the start and is closed under the steps. -/
theorem FirstPhase.mem_of_closed (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {S : List (List ℕ)} (h0 : List.range n ∈ S)
    (hS : ∀ L ∈ S, ∀ i, ∀ L' ∈ next w k M L i, L' ∈ S) {σ : List (Fin n)}
    {c : Fin n → Fin n} (h : FirstPhase (natNetwork w hw) σ c) :
    ∃ L ∈ S, isMax w k M L = true ∧ Fin.val ∘ c = label L := by
  obtain ⟨t, hr, hm⟩ := h
  have hr' : Run (natNetwork w hw) (List.replicate t σ).flatten (label (List.range n))
      (Fin.val ∘ c) := by
    rw [label_range]
    exact hr.comp (f := (Fin.val : Fin n → ℕ)) Fin.val_injective
  obtain ⟨L, hL, -, hcL⟩ := (run_natNetwork_iff hk hM hpos (by simp)).1 hr'
  refine ⟨L, Compute.mem_of_closed w k M hS h0 hL, ?_, hcL⟩
  rwa [← isLocalMax_natNetwork_iff (hw := hw) hk hM hpos, ← hcL,
    isLocalMax_comp (f := (Fin.val : Fin n → ℕ)) Fin.val_injective]

end FirstPhase

section Passes

open Compute

variable {w : Fin n → Fin n → ℕ} {hw : ∀ i j, w i j = w j i} {k : Fin n → ℕ} {M : ℕ}

/-- The first pass, when the first phase finds the communities of `q` for every breaking rule. -/
theorem passInOrder_bot_iff (hk : ∀ i, k i = ∑ j, w i j) (hM : M = ∑ i, k i) (hpos : 0 < M)
    {σ : List (Fin n)} (hσ : ∀ i, i ∈ σ) {κ : Type*} {q : Fin n → κ} (t : ℕ)
    (h : ∀ L ∈ states w k M (List.replicate t σ).flatten [List.range n], isMax w k M L = true ∧
      ∀ i j, label L i = label L j ↔ q i = q j) {P : Setoid (Fin n)} :
    PassInOrder (natNetwork w hw) ⊥ (σ.map (Quotient.mk ⊥)) P ↔ P = Setoid.ker q := by
  replace h := fun L (hL : L ∈ runs w k M (List.replicate t σ).flatten (List.range n)) =>
    h L (mem_states w k M (List.mem_singleton_self _) hL)
  have key : ∀ c, FirstPhase (natNetwork w hw) σ c → Setoid.ker c = Setoid.ker q := by
    intro c hc
    obtain ⟨L, hL, hcL⟩ := hc.mem_runs_sweeps hk hM hpos t fun L hL => (h L hL).1
    refine Setoid.ext fun i j => ?_
    change c i = c j ↔ q i = q j
    rw [← (h L hL).2, ← hcL]
    exact Fin.val_injective.eq_iff.symm
  constructor
  · intro hP
    obtain ⟨c, hc, rfl⟩ := hP.firstPhase
    refine key c ?_
    have hid : (σ.map (Quotient.mk ⊥)).map (botEquiv (Fin n)) = σ := by
      rw [List.map_map]
      exact List.map_id σ
    rwa [hid] at hc
  · rintro rfl
    obtain ⟨c, hc⟩ := exists_firstPhase (natNetwork w hw) hσ
    rw [← key c hc]
    exact hc.passInOrder

variable {l : ℕ} {q : Fin n → Fin l} {w' : Fin l → Fin l → ℕ} {hw' : ∀ a b, w' a b = w' b a}
  {k' : Fin l → ℕ} {M' : ℕ}

open scoped Classical in
/-- The network of the communities of `q`, from its weights. -/
theorem isIso_aggregate_natNetwork (hq : Surjective q)
    (h : ∀ a b, w' a b = ∑ i with q i = a, ∑ j with q j = b, w i j) :
    IsIso (aggregate (natNetwork w hw) (Setoid.ker q)) (natNetwork w' hw')
      (Setoid.quotientKerEquivOfSurjective q hq) :=
  isIso_aggregate_ker hq fun a b => by
    change ((w' a b : ℕ) : ℝ) = _
    rw [h]; push_cast; rfl

/-- The passes stop at the communities of `q` when no move improves the modularity on their
network. -/
theorem isStable_of_isMax (hq : Surjective q)
    (h : ∀ a b, w' a b = ∑ i with q i = a, ∑ j with q j = b, w i j) (hw' : ∀ a b, w' a b = w' b a)
    (hk : ∀ a, k' a = ∑ b, w' a b) (hM : M' = ∑ a, k' a) (hpos : 0 < M')
    (hmax : isMax w' k' M' (List.range l) = true) :
    IsStable (natNetwork w hw) (Setoid.ker q) := by
  classical
  have h1 : IsLocalMax (natNetwork w' hw') (label (List.range l)) :=
    (isLocalMax_natNetwork_iff hk hM hpos).2 hmax
  rw [label_range] at h1
  have h2 := (isLocalMax_comp (f := (Fin.val : Fin l → ℕ)) Fin.val_injective (c := id)).1 h1
  let e := Setoid.quotientKerEquivOfSurjective q hq
  have h3 := (isIso_aggregate_natNetwork (hw := hw) (hw' := hw') hq h).symm.isLocalMax
    e.symm.injective h2
  have he : ⇑e.symm ∘ id ∘ ⇑e.symm.symm = id := by ext C; simp
  rw [he] at h3
  exact h3

theorem IsStable.pass_iff {V : Type*} [Fintype V] {G : Network V} {P P' : Setoid V}
    (h : IsStable G P) : Pass G P P' ↔ P' = P := by
  refine ⟨h.pass_eq, ?_⟩
  rintro rfl
  obtain ⟨Q, hQ⟩ := exists_pass G P'
  exact h.pass_eq hQ ▸ hQ

/-- The pass from the communities of `q`, for every order and breaking rule, when all the local
maxima in a list `S` of labellings that is closed under the steps are the communities of `r`. -/
theorem pass_iff_of_closed (hq : Surjective q)
    (h : ∀ a b, w' a b = ∑ i with q i = a, ∑ j with q j = b, w i j) (hw' : ∀ a b, w' a b = w' b a)
    (hk : ∀ a, k' a = ∑ b, w' a b) (hM : M' = ∑ a, k' a) (hpos : 0 < M') {κ : Type*}
    {r : Fin n → κ} (S : List (List ℕ)) (h0 : List.range l ∈ S)
    (hS : ∀ L ∈ S, ∀ a, ∀ L' ∈ next w' k' M' L a, L' ∈ S)
    (hmax : ∀ L ∈ S, isMax w' k' M' L = true →
      ∀ i j, label L (q i) = label L (q j) ↔ r i = r j) {P : Setoid (Fin n)} :
    Pass (natNetwork w hw) (Setoid.ker q) P ↔ P = Setoid.ker r := by
  classical
  have key : ∀ P, Pass (natNetwork w hw) (Setoid.ker q) P → P = Setoid.ker r := by
    intro P hP
    obtain ⟨σ, c, -, hc, rfl⟩ := hP.firstPhase_of_isIso (isIso_aggregate_natNetwork
      (hw' := hw') hq h)
    obtain ⟨L, hL, hm, hcL⟩ := hc.mem_of_closed hk hM hpos h0 hS
    refine Setoid.ext fun i j => ?_
    change c (q i) = c (q j) ↔ r i = r j
    rw [← hmax L hL hm, ← hcL]
    exact Fin.val_injective.eq_iff.symm
  refine ⟨key P, ?_⟩
  rintro rfl
  obtain ⟨Q, hQ⟩ := exists_pass (natNetwork w hw) (Setoid.ker q)
  exact key Q hQ ▸ hQ

end Passes

end Louvain
