module

public import Louvain.Modularity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! # The first phase

The first phase can always be carried out, it stops, and it stops at a local maximum of the
modularity. -/

@[expose] public section

open Finset Function

namespace Louvain

variable {V ι : Type*} [Fintype V] (G : Network V)

/-- A node can always be considered: among finitely many neighbours, one has the largest gain. -/
theorem exists_consider (c : V → ι) (i : V) : ∃ c', Consider G c i c' := by
  classical
  by_cases h : ∃ j, G.Neighbour i j ∧ 0 < gain G c i (c j)
  · obtain ⟨j₀, hj₀, hpos⟩ := h
    obtain ⟨j, hj, hmax⟩ := exists_max_image ({j | G.Neighbour i j} : Finset V)
      (fun j => gain G c i (c j)) ⟨j₀, by simpa using hj₀⟩
    simp only [mem_filter, mem_univ, true_and] at hj hmax
    exact ⟨_, .move j hj (hpos.trans_le (hmax j₀ hj₀)) hmax⟩
  · push Not at h
    exact ⟨c, .stay h⟩

theorem exists_run (l : List V) (c : V → ι) : ∃ c', Run G l c c' := by
  induction l generalizing c with
  | nil => exact ⟨c, .nil c⟩
  | cons i l ih =>
    obtain ⟨c', h⟩ := exists_consider G c i
    obtain ⟨c'', h'⟩ := ih c'
    exact ⟨c'', .cons h h'⟩

variable {G}

theorem Consider.eq_or_lt {c c' : V → ι} {i : V} (h : Consider G c i c') :
    c' = c ∨ modularity G c < modularity G c' := by
  cases h with
  | move j _ pos _ => exact .inr (by rw [gain] at pos; linarith)
  | stay _ => exact .inl rfl

theorem Run.le {l : List V} {c c' : V → ι} (h : Run G l c c') :
    modularity G c ≤ modularity G c' := by
  induction h with
  | nil c => exact le_rfl
  | cons h _ ih =>
    rcases h.eq_or_lt with rfl | h
    exacts [ih, h.le.trans ih]

theorem run_append {l₁ l₂ : List V} {c c' : V → ι} :
    Run G (l₁ ++ l₂) c c' ↔ ∃ d, Run G l₁ c d ∧ Run G l₂ d c' := by
  induction l₁ generalizing c with
  | nil =>
    refine ⟨fun h => ⟨c, .nil c, h⟩, ?_⟩
    rintro ⟨d, h, h'⟩
    cases h
    exact h'
  | cons i l ih =>
    constructor
    · intro h
      cases h with
      | cons h h' =>
        obtain ⟨d, h1, h2⟩ := ih.1 h'
        exact ⟨d, .cons h h1, h2⟩
    · rintro ⟨d, h, h'⟩
      cases h with
      | cons h h'' => exact .cons h (ih.2 ⟨d, h'', h'⟩)

/-- At a local maximum nothing moves. -/
theorem IsLocalMax.run_eq {c c' : V → ι} (hc : IsLocalMax G c) {l : List V} (h : Run G l c c') :
    c' = c := by
  induction h with
  | nil c => rfl
  | cons h _ ih =>
    cases h with
    | move j hj pos _ => exact absurd (hc _ j hj) (not_le.2 pos)
    | stay _ => exact ih hc

/-- After all the nodes have been considered, either nothing has moved and the partition is a local
maximum, or the modularity has increased. -/
theorem Run.isLocalMax_or_lt {l : List V} {c c' : V → ι} (h : Run G l c c') :
    (c' = c ∧ ∀ i ∈ l, ∀ j, G.Neighbour i j → gain G c i (c j) ≤ 0) ∨
      modularity G c < modularity G c' := by
  induction h with
  | nil c => exact .inl ⟨rfl, by simp⟩
  | @cons i l c c' c'' h h' ih =>
    cases h with
    | move j _ pos _ =>
      right
      rw [gain] at pos
      have := h'.le
      linarith
    | stay hs =>
      rcases ih with ⟨h1, h2⟩ | h
      · refine .inl ⟨h1, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha
        exacts [hs, h2 a ha]
      · exact .inr h

/-- The first phase stops, at a local maximum of the modularity (`claim:phase1`): whatever the order
of the nodes and the breaking rule, no move improves the modularity once the nodes have been
considered as many times as there are ways to label them. -/
theorem isLocalMax_of_sweeps [Fintype ι] [DecidableEq V] {σ : List V} (hσ : ∀ i, i ∈ σ) {t : ℕ}
    (ht : Fintype.card (V → ι) ≤ t) {c c' : V → ι}
    (h : Run G (List.replicate t σ).flatten c c') : IsLocalMax G c' := by
  classical
  let rank : (V → ι) → ℕ := fun d => #{e : V → ι | modularity G d < modularity G e}
  have key : ∀ t, ∀ c : V → ι, Run G (List.replicate t σ).flatten c c' →
      IsLocalMax G c' ∨ rank c' + t ≤ rank c := by
    intro t
    induction t with
    | zero =>
      intro c h
      simp only [List.replicate_zero, List.flatten_nil] at h
      cases h
      exact .inr le_rfl
    | succ t ih =>
      intro c h
      rw [List.replicate_succ, List.flatten_cons, run_append] at h
      obtain ⟨d, h1, h2⟩ := h
      rcases h1.isLocalMax_or_lt with ⟨rfl, hd⟩ | hlt
      · have hmax : IsLocalMax G d := fun i j hj => hd i (hσ i) j hj
        exact .inl (by rw [hmax.run_eq h2]; exact hmax)
      · refine (ih d h2).imp_right fun hr => ?_
        have : rank d < rank c := by
          refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨d, by simpa using hlt, by simp⟩)
          intro e he
          simp only [mem_filter, mem_univ, true_and] at he ⊢
          exact hlt.trans he
        omega
  refine (key t c h).resolve_right fun hr => ?_
  have : rank c < Fintype.card (V → ι) :=
    card_lt_card ((ssubset_univ_iff).2 fun h => by
      have := h ▸ mem_univ c
      simp at this)
  omega

/-- The first phase has a result for every order of the nodes (`claim:phase1`). -/
theorem exists_firstPhase (G : Network V) {σ : List V} (hσ : ∀ i, i ∈ σ) :
    ∃ c, FirstPhase G σ c := by
  classical
  obtain ⟨c, h⟩ := exists_run G (List.replicate (Fintype.card (V → V)) σ).flatten id
  exact ⟨c, _, h, isLocalMax_of_sweeps hσ le_rfl h⟩

/-- On a network without self-loops, as the original network is, no individual move at all improves
the modularity of a local maximum: neither to a community without neighbours of the node nor to a
new community (`claim:phase1`). -/
theorem IsLocalMax.gain_nonpos {c : V → ι} (hc : IsLocalMax G c) (loopless : ∀ i, G.weight i i = 0)
    (i : V) (l : ι) : gain G c i l ≤ 0 := by
  classical
  rcases G.totalWeight_nonneg.eq_or_lt with h0 | hpos
  · simp [gain_eq_pull, ← h0]
  have hinv : 0 < 1 / G.totalWeight := by positivity
  have hle : ∀ j, G.Neighbour i j → pull G c i (c j) ≤ pull G c i (c i) := by
    intro j hj
    have := hc i j hj
    rw [gain_eq_pull] at this
    nlinarith
  have hexcess : ∀ j, j ≠ i → ¬ G.Neighbour i j → excess G i j ≤ 0 := by
    intro j hj hn
    have hw : G.weight i j = 0 :=
      le_antisymm (not_lt.1 fun h => hn ⟨hj, h⟩) (G.nonneg i j)
    have : 0 ≤ G.degree i * G.degree j / (2 * G.totalWeight) :=
      div_nonneg (mul_nonneg (G.degree_nonneg i) (G.degree_nonneg j)) (by linarith)
    rw [excess, hw]; linarith
  -- the communities of `i` and of its neighbours have a nonnegative total excess with `i`
  have hown : 0 ≤ pull G c i (c i) := by
    by_contra hneg
    push Not at hneg
    let N : Finset ι := insert (c i) (({j | G.Neighbour i j} : Finset V).image c)
    have h1 : ∑ l ∈ N, pull G c i l < 0 := by
      refine sum_neg (fun l hl => ?_) ⟨c i, mem_insert_self _ _⟩
      rcases mem_insert.1 hl with rfl | hl
      · exact hneg
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
        exact (hle j (by simpa using hj)).trans_lt hneg
    have h2 : ∑ l ∈ N, pull G c i l = ∑ j, if j ≠ i ∧ c j ∈ N then excess G i j else 0 := by
      simp only [pull]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    have h3 : ∑ j, (if j ≠ i then excess G i j else 0)
        ≤ ∑ j, if j ≠ i ∧ c j ∈ N then excess G i j else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      by_cases hN : c j ∈ N
      · simp [hj, hN]
      · simp only [hj, hN, ne_eq, not_false_eq_true, and_false, ite_true, ite_false]
        refine hexcess j hj fun hn => hN ?_
        exact mem_insert_of_mem (mem_image_of_mem c (by simpa using hn))
    have h4 : ∑ j, (if j ≠ i then excess G i j else 0)
        = G.degree i * G.degree i / (2 * G.totalWeight) := by
      have hs : ∑ j, excess G i j = 0 := by
        simp only [excess, sum_sub_distrib, ← sum_div, ← mul_sum, ← G.two_mul_totalWeight]
        rw [mul_div_assoc, div_self (by linarith : 2 * G.totalWeight ≠ 0), mul_one, Network.degree,
          sub_self]
      have hsplit :
          ∑ j, (if j ≠ i then excess G i j else 0) = ∑ j, excess G i j - excess G i i := by
        rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
        simp only [ne_eq, not_true_eq_false, ite_false, add_zero]
        congr 1
        exact sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
      rw [hsplit, hs, excess, loopless i]; ring
    have h5 : 0 ≤ G.degree i * G.degree i / (2 * G.totalWeight) :=
      div_nonneg (mul_self_nonneg _) (by linarith)
    linarith
  rw [gain_eq_pull]
  refine mul_nonpos_of_nonneg_of_nonpos hinv.le (sub_nonpos.2 ?_)
  by_cases h : ∃ j, G.Neighbour i j ∧ c j = l
  · obtain ⟨j, hj, rfl⟩ := h
    exact hle j hj
  · push Not at h
    refine le_trans (sum_nonpos fun j _ => ?_) hown
    split_ifs with hj
    · exact hexcess j hj.1 fun hn => h j hn hj.2
    · exact le_rfl

end Louvain
