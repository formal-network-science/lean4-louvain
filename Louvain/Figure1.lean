module

public import Louvain.Links

/-! # Figure 1

The example with which the paper illustrates the passes: `16` nodes, `4` communities after the
first pass, `2` after the second. The weights of the self-loops in the figure, `14`, `4`, `16` and
`2`, then `26` and `24`, count each link inside a community twice. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The links of each node of Figure 1, as binary digits. -/
def figureDigits : Fin 16 → ℕ :=
  ![60, 148, 115, 129, 1031, 2181, 2180, 106, 52736, 20736, 30992, 9568, 1536, 3072, 1792, 256]

/-- The weights of the network of Figure 1. -/
def figureBit : Fin 16 → Fin 16 → ℕ := bitWeight figureDigits

/-- The degrees of the nodes of Figure 1. -/
def figureDegree : Fin 16 → ℕ := ![4, 3, 5, 2, 4, 4, 3, 4, 5, 3, 6, 5, 2, 2, 3, 1]

/-- The weights after the first pass in Figure 1. -/
def figureWeight₁ : Fin 4 → Fin 4 → ℕ :=
  ![![14, 4, 1, 1], ![4, 4, 0, 1], ![1, 0, 16, 3], ![1, 1, 3, 2]]

/-- The weights after the second pass in Figure 1. -/
def figureWeight₂ : Fin 2 → Fin 2 → ℕ := ![![26, 3], ![3, 24]]

theorem figureBit_comm : ∀ i j, figureBit i j = figureBit j i := by decide +kernel

theorem figureWeight₁_comm : ∀ i j, figureWeight₁ i j = figureWeight₁ j i := by decide +kernel

theorem figureWeight₂_comm : ∀ i j, figureWeight₂ i j = figureWeight₂ j i := by decide +kernel

theorem figureDegree_eq : ∀ i, figureDegree i = ∑ j, figureBit i j := by decide +kernel

theorem figureFirst_surjective : Surjective figureFirst := by unfold Surjective; decide +kernel

theorem figureSecond_surjective : Surjective figureSecond := by unfold Surjective; decide +kernel

theorem figureWeight₁_eq : ∀ a b, figureWeight₁ a b
    = ∑ i with figureFirst i = a, ∑ j with figureFirst j = b, figureBit i j := by
  decide +kernel

theorem figureWeight₂_eq : ∀ a b, figureWeight₂ a b
    = ∑ i with figureSecond i = a, ∑ j with figureSecond j = b, figureBit i j := by
  decide +kernel

theorem ofSimpleGraph_figureGraph :
    ofSimpleGraph figureGraph = natNetwork figureBit figureBit_comm :=
  ofSimpleGraph_graphOfLinks figureBit_comm (by decide +kernel)

/-- Four sweeps from single nodes, for every breaking rule. -/
theorem figure_runs₁ : ∀ L ∈ runs figureBit figureDegree 56
      (List.replicate 4 (List.finRange 16)).flatten (List.range 16),
    isMax figureBit figureDegree 56 L = true ∧
      ∀ i j, label L i = label L j ↔ figureFirst i = figureFirst j := by
  decide +kernel

/-- Three sweeps from the communities of the first pass, for every order and breaking rule. -/
theorem figure_runs₂ : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    ∀ L ∈ runs figureWeight₁ ![20, 9, 20, 7] 56 (List.replicate 3 [a, b, c, d]).flatten
        (List.range 4),
      isMax figureWeight₁ ![20, 9, 20, 7] 56 L = true ∧
        ∀ i j, label L (figureFirst i) = label L (figureFirst j) ↔
          figureSecond i = figureSecond j := by
  decide +kernel

theorem isStable_figureSecond :
    IsStable (natNetwork figureBit figureBit_comm) (Setoid.ker figureSecond) :=
  isStable_of_isMax figureSecond_surjective figureWeight₂_eq figureWeight₂_comm (k' := ![29, 27])
    (M' := 56) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)

/-- The second pass on the network of Figure 1. -/
theorem figure_secondPass {P : Setoid (Fin 16)}
    (h : Pass (natNetwork figureBit figureBit_comm) (Setoid.ker figureFirst) P) :
    P = Setoid.ker figureSecond := by
  classical
  obtain ⟨σ, c, hσ, hc, rfl⟩ := h.firstPhase_of_isIso (isIso_aggregate_natNetwork
    (hw' := figureWeight₁_comm) figureFirst_surjective figureWeight₁_eq)
  have hlen : σ.length = 4 := by
    rw [← List.toFinset_card_of_nodup hσ.1, show σ.toFinset = univ by ext i; simp [hσ.2 i]]
    simp
  obtain ⟨a, b, c', d, rfl⟩ : ∃ a b c d, σ = [a, b, c, d] := by
    match σ, hlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hruns := figure_runs₂ a b c' d hσ.1
  obtain ⟨L, hL, hcL⟩ := hc.mem_runs_sweeps (k := ![20, 9, 20, 7]) (M := 56) (by decide +kernel)
    (by decide +kernel) (by norm_num) 3 fun L hL => (hruns L hL).1
  refine Setoid.ext fun i j => ?_
  change c (figureFirst i) = c (figureFirst j) ↔ figureSecond i = figureSecond j
  rw [← (hruns L hL).2, ← hcL]
  exact Fin.val_injective.eq_iff.symm

open scoped Classical in
/-- **Figure 1** (`fig:1`): with the nodes in the order of their numbers, the first pass finds the
`4` communities of the figure for every breaking rule, and the weights between them are those of the
figure; the second pass finds its `2` communities for every order and breaking rule, with the
weights of the figure; and a third pass changes nothing. -/
theorem figure1 :
    (∀ P, PassInOrder (ofSimpleGraph figureGraph) ⊥ ((List.finRange 16).map (Quotient.mk ⊥)) P ↔
      P = Setoid.ker figureFirst) ∧
    (∀ i j, (aggregate (ofSimpleGraph figureGraph) (Setoid.ker figureFirst)).weight ⟦i⟧ ⟦j⟧
      = (![![14, 4, 1, 1], ![4, 4, 0, 1], ![1, 0, 16, 3], ![1, 1, 3, 2]] : Fin 4 → Fin 4 → ℕ)
        (figureFirst i) (figureFirst j)) ∧
    (∀ P, Pass (ofSimpleGraph figureGraph) (Setoid.ker figureFirst) P ↔
      P = Setoid.ker figureSecond) ∧
    (∀ i j, (aggregate (ofSimpleGraph figureGraph) (Setoid.ker figureSecond)).weight ⟦i⟧ ⟦j⟧
      = (![![26, 3], ![3, 24]] : Fin 2 → Fin 2 → ℕ) (figureSecond i) (figureSecond j)) ∧
    ∀ P, Pass (ofSimpleGraph figureGraph) (Setoid.ker figureSecond) P ↔
      P = Setoid.ker figureSecond := by
  rw [ofSimpleGraph_figureGraph]
  have iff : ∀ {P Q : Setoid (Fin 16)}, (∀ P', Pass (natNetwork figureBit figureBit_comm) P P' →
      P' = Q) → ∀ P', Pass (natNetwork figureBit figureBit_comm) P P' ↔ P' = Q := by
    intro P Q h P'
    obtain ⟨R, hR⟩ := exists_pass (natNetwork figureBit figureBit_comm) P
    exact ⟨h P', fun h' => by rwa [h', ← h R hR]⟩
  refine ⟨fun P => passInOrder_bot_iff figureDegree_eq (by decide +kernel) (by norm_num)
    List.mem_finRange 4 figure_runs₁, fun i j => ?_, iff fun P => figure_secondPass,
    fun i j => ?_, iff fun P => isStable_figureSecond.pass_eq⟩
  · exact (isIso_aggregate_natNetwork (hw' := figureWeight₁_comm) figureFirst_surjective
      figureWeight₁_eq ⟦i⟧ ⟦j⟧).symm
  · exact (isIso_aggregate_natNetwork (hw' := figureWeight₂_comm) figureSecond_surjective
      figureWeight₂_eq ⟦i⟧ ⟦j⟧).symm

end Louvain
