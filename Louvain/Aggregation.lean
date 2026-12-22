module

public import Louvain.FirstPhase

/-! # The network of the communities

The second phase preserves the modularity: a partition of the network of the communities has the
modularity of the partition that it induces on the original nodes. The algorithm does not depend on
the names of the nodes. -/

@[expose] public section

open Finset Function

namespace Louvain

variable {V W ι κ : Type*} [Fintype V] [Fintype W]

/-- The modularity depends only on which nodes are together. -/
theorem modularity_congr (G : Network V) {c : V → ι} {d : V → κ}
    (h : ∀ i j, c i = c j ↔ d i = d j) : modularity G c = modularity G d := by
  simp only [modularity]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : c i = c j
  · rw [ite_eq_left hij, ite_eq_left ((h i j).1 hij)]
  · rw [ite_eq_right hij, ite_eq_right fun h' => hij ((h i j).2 h')]

section Aggregate

variable (G : Network V) (P : Setoid V)

open scoped Classical in
theorem sum_aggregate (h : Quotient P → Quotient P → ℝ) :
    ∑ C, ∑ D, (aggregate G P).weight C D * h C D = ∑ i, ∑ j, G.weight i j * h ⟦i⟧ ⟦j⟧ := by
  have h1 : ∀ C D : Quotient P, (aggregate G P).weight C D * h C D
      = ∑ i, ∑ j, if (⟦i⟧ : Quotient P) = C then
          (if (⟦j⟧ : Quotient P) = D then G.weight i j * h ⟦i⟧ ⟦j⟧ else 0) else 0 := by
    intro C D
    simp only [aggregate, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : (⟦i⟧ : Quotient P) = C
    · by_cases hj : (⟦j⟧ : Quotient P) = D
      · simp [hi, hj]
      · simp [hj]
    · simp [hi]
  simp only [h1]
  calc _ = ∑ C, ∑ i, ∑ D, ∑ j, (if (⟦i⟧ : Quotient P) = C then
          (if (⟦j⟧ : Quotient P) = D then G.weight i j * h ⟦i⟧ ⟦j⟧ else 0) else 0) :=
        sum_congr rfl fun C _ => sum_comm
    _ = ∑ i, ∑ C, ∑ D, ∑ j, (if (⟦i⟧ : Quotient P) = C then
          (if (⟦j⟧ : Quotient P) = D then G.weight i j * h ⟦i⟧ ⟦j⟧ else 0) else 0) := sum_comm
    _ = ∑ i, ∑ j, G.weight i j * h ⟦i⟧ ⟦j⟧ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (⟦i⟧ : Quotient P) (fun C _ hC => by simp [hC.symm]) (by simp), sum_comm]
        simp

open scoped Classical in
theorem degree_aggregate (C : Quotient P) :
    (aggregate G P).degree C = ∑ i, if (⟦i⟧ : Quotient P) = C then G.degree i else 0 := by
  simp only [Network.degree, aggregate]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  by_cases hi : (⟦i⟧ : Quotient P) = C <;> simp [hi]

open scoped Classical in
/-- The second phase keeps the sum of the weights of the links. -/
theorem totalWeight_aggregate : (aggregate G P).totalWeight = G.totalWeight := by
  have := sum_aggregate G P fun _ _ => 1
  simp only [mul_one] at this
  rw [Network.totalWeight, Network.totalWeight, this]

open scoped Classical in
/-- A partition of the network of the communities has the modularity of the partition that it
induces on the original network (`claim:aggregate`). -/
theorem modularity_aggregate (d : Quotient P → ι) :
    modularity (aggregate G P) d = modularity G fun i => d ⟦i⟧ := by
  rw [modularity, modularity, totalWeight_aggregate]
  congr 1
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  · exact sum_aggregate G P fun C D => if d C = d D then 1 else 0
  · have h : ∀ C D : Quotient P, (aggregate G P).degree C * (aggregate G P).degree D
        / (2 * G.totalWeight) * (if d C = d D then (1 : ℝ) else 0)
        = ∑ i, ∑ j, if (⟦i⟧ : Quotient P) = C then (if (⟦j⟧ : Quotient P) = D then
            G.degree i * G.degree j / (2 * G.totalWeight)
              * (if d ⟦i⟧ = d ⟦j⟧ then (1 : ℝ) else 0) else 0) else 0 := by
      intro C D
      rw [degree_aggregate, degree_aggregate, sum_mul_sum, sum_div, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases hi : (⟦i⟧ : Quotient P) = C
      · by_cases hj : (⟦j⟧ : Quotient P) = D
        · simp [hi, hj]
        · simp [hj]
      · simp [hi]
    simp only [h]
    calc _ = ∑ C, ∑ i, ∑ D, ∑ j, _ := sum_congr rfl fun C _ => sum_comm
      _ = ∑ i, ∑ C, ∑ D, ∑ j, _ := sum_comm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (⟦i⟧ : Quotient P) (fun C _ hC => by simp [hC.symm]) (by simp), sum_comm]
        simp

open scoped Classical in
/-- The network of the communities, each in a community of its own, has the modularity of the
partition it comes from (`claim:aggregate`). -/
theorem modularity_aggregate_id :
    modularity (aggregate G P) id = modularity G (Quotient.mk P) :=
  modularity_aggregate G P id

end Aggregate

section Rename

variable {G : Network V} {H : Network W}

/-- An isomorphism of networks: a renaming of the nodes that keeps the weights. -/
def IsIso (G : Network V) (H : Network W) (e : V ≃ W) : Prop :=
  ∀ i j, H.weight (e i) (e j) = G.weight i j

omit [Fintype V] [Fintype W] in
theorem IsIso.symm {e : V ≃ W} (h : IsIso G H e) : IsIso H G e.symm := fun i j => by
  rw [← h, e.apply_symm_apply, e.apply_symm_apply]

theorem IsIso.degree {e : V ≃ W} (h : IsIso G H e) (i : V) : H.degree (e i) = G.degree i := by
  simp only [Network.degree, ← e.sum_comp, h i]

theorem IsIso.totalWeight {e : V ≃ W} (h : IsIso G H e) : H.totalWeight = G.totalWeight := by
  have := H.two_mul_totalWeight
  rw [← e.sum_comp] at this
  simp only [h.degree, ← G.two_mul_totalWeight] at this
  linarith

theorem IsIso.modularity {e : V ≃ W} (h : IsIso G H e) (c : W → ι) :
    modularity G (c ∘ e) = modularity H c := by
  classical
  simp only [Louvain.modularity, h.totalWeight, ← h _ _, ← h.degree, comp_apply]
  congr 1
  rw [← e.sum_comp]
  exact sum_congr rfl fun i _ => (e.sum_comp fun j => (H.weight (e i) j - H.degree (e i)
    * H.degree j / (2 * G.totalWeight)) * if c (e i) = c j then 1 else 0)

theorem IsIso.gain {e : V ≃ W} (h : IsIso G H e) {f : ι → κ} (hf : Injective f) (c : V → ι) (i : V)
    (l : ι) : gain H (f ∘ c ∘ e.symm) (e i) (f l) = gain G c i l := by
  classical
  have h1 : update (f ∘ c ∘ e.symm) (e i) (f l) = f ∘ update c i l ∘ e.symm := by
    ext w
    by_cases hw : w = e i
    · subst hw; simp
    · have : e.symm w ≠ i := fun h => hw (by rw [← h, e.apply_symm_apply])
      simp [hw, this]
  have h2 : ∀ d : V → ι, Louvain.modularity H (f ∘ d ∘ e.symm) = Louvain.modularity G d := by
    intro d
    rw [← h.modularity]
    exact modularity_congr G fun i j => by simp [hf.eq_iff]
  rw [Louvain.gain, Louvain.gain, ← h2 (update c i l), ← h2 c, ← h1]

omit [Fintype V] [Fintype W] in
theorem IsIso.neighbour {e : V ≃ W} (h : IsIso G H e) (i j : V) :
    H.Neighbour (e i) (e j) ↔ G.Neighbour i j := by
  simp [Network.Neighbour, h i j]

theorem IsIso.consider {e : V ≃ W} (h : IsIso G H e) {f : ι → κ} (hf : Injective f) {c c' : V → ι}
    {i : V} (hc : Consider G c i c') :
    Consider H (f ∘ c ∘ e.symm) (e i) (f ∘ c' ∘ e.symm) := by
  classical
  have hg : ∀ j, Louvain.gain H (f ∘ c ∘ e.symm) (e i) ((f ∘ c ∘ e.symm) (e j))
      = Louvain.gain G c i (c j) := fun j => by
    simpa using h.gain hf c i (c j)
  cases hc with
  | move j hj pos max =>
    have h1 : f ∘ update c i (c j) ∘ e.symm
        = update (f ∘ c ∘ e.symm) (e i) ((f ∘ c ∘ e.symm) (e j)) := by
      ext w
      by_cases hw : w = e i
      · subst hw; simp
      · have : e.symm w ≠ i := fun h => hw (by rw [← h, e.apply_symm_apply])
        simp [hw, this]
    have := Consider.move (G := H) (c := f ∘ c ∘ e.symm) (i := e i) (e j) ((h.neighbour i j).2 hj)
      (by rw [hg]; exact pos) (fun j' hj' => by
        obtain ⟨j', rfl⟩ := e.surjective j'
        rw [hg, hg]
        exact max j' ((h.neighbour i j').1 hj'))
    convert this using 1
  | stay hs =>
    refine .stay fun j hj => ?_
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hg]
    exact hs j ((h.neighbour i j).1 hj)

theorem IsIso.run {e : V ≃ W} (h : IsIso G H e) {f : ι → κ} (hf : Injective f) {c c' : V → ι}
    {l : List V} (hr : Run G l c c') : Run H (l.map e) (f ∘ c ∘ e.symm) (f ∘ c' ∘ e.symm) := by
  induction hr with
  | nil c => exact .nil _
  | cons hc _ ih => exact .cons (h.consider hf hc) ih

theorem IsIso.isLocalMax {e : V ≃ W} (h : IsIso G H e) {f : ι → κ} (hf : Injective f) {c : V → ι}
    (hc : IsLocalMax G c) : IsLocalMax H (f ∘ c ∘ e.symm) := by
  intro i j hj
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simpa using (h.gain hf c i (c j)).trans_le (hc i j ((h.neighbour i j).1 hj))

/-- The first phase does not depend on the names of the nodes. -/
theorem IsIso.firstPhase {e : V ≃ W} (h : IsIso G H e) {σ : List V} {c : V → V}
    (hc : FirstPhase G σ c) : FirstPhase H (σ.map e) (e ∘ c ∘ e.symm) := by
  obtain ⟨t, hr, hm⟩ := hc
  refine ⟨t, ?_, h.isLocalMax e.injective hm⟩
  have := h.run e.injective hr
  rw [List.map_flatten, List.map_replicate] at this
  convert this using 1
  ext w
  simp

omit [Fintype W] in
/-- The names of the communities: when `q` sends the nodes onto `W`, the network of the communities
of `q` is a network on `W`, with the sums of the weights between the communities. -/
theorem isIso_aggregate_ker [DecidableEq W] {q : V → W} (hq : Surjective q)
    (hH : ∀ a b, H.weight a b = ∑ i with q i = a, ∑ j with q j = b, G.weight i j) :
    IsIso (aggregate G (Setoid.ker q)) H (Setoid.quotientKerEquivOfSurjective q hq) := by
  classical
  intro C D
  induction C using Quotient.ind with | _ i
  induction D using Quotient.ind with | _ j
  have hmk : ∀ a b : V, (⟦a⟧ : Quotient (Setoid.ker q)) = ⟦b⟧ ↔ q a = q b := fun a b => Quotient.eq
  change H.weight (q i) (q j) = ∑ a, ∑ b, _
  simp only [hH, hmk, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : q a = q i <;> simp [ha]

end Rename

end Louvain
