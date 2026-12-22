module

public import Louvain.Links

/-! # The order of the nodes

A network of six nodes on which the output of the algorithm depends on the order in which the first
pass considers the nodes, whatever the breaking rule and the orders of the later passes. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- A network of six nodes and nine links. -/
def orderGraph : SimpleGraph (Fin 6) := graphOfLinks 6
  [(0, 1), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]

/-- The weights of `orderGraph`. -/
def orderBit : Fin 6 → Fin 6 → ℕ := bitWeight ![50, 57, 48, 34, 7, 15]

/-- The output from the order `0, 1, 2, 3, 4, 5`. -/
def orderFirst : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 1]

/-- The output from the order `3, 2, 5, 4, 0, 1`. -/
def orderOther : Fin 6 → Fin 2 := ![0, 0, 1, 0, 1, 0]

theorem orderBit_comm : ∀ i j, orderBit i j = orderBit j i := by decide +kernel

theorem orderDegree_eq : ∀ i, (![3, 4, 2, 2, 3, 4] : Fin 6 → ℕ) i = ∑ j, orderBit i j := by
  decide +kernel

theorem ofSimpleGraph_orderGraph :
    ofSimpleGraph orderGraph = natNetwork orderBit orderBit_comm :=
  ofSimpleGraph_graphOfLinks orderBit_comm (by decide +kernel)

/-- When the first pass in some order gives the communities of `q` for every breaking rule, and
these are stable, the algorithm ends there. -/
theorem orderGraph_hierarchy {q : Fin 6 → Fin 2} {σ : List (Fin 6)}
    (hσ : IsOrder σ)
    (h : ∀ L ∈ states orderBit ![3, 4, 2, 2, 3, 4] 18 (List.replicate 2 σ).flatten [List.range 6],
      isMax orderBit ![3, 4, 2, 2, 3, 4] 18 L = true ∧ ∀ i j, label L i = label L j ↔ q i = q j)
    (hq : IsStable (natNetwork orderBit orderBit_comm) (Setoid.ker q)) :
    (∀ H, IsHierarchy (ofSimpleGraph orderGraph) H →
      PassInOrder (ofSimpleGraph orderGraph) ⊥ (σ.map (Quotient.mk ⊥)) (H 1) →
        ∀ k ≥ 1, H k = Setoid.ker q) ∧ IsOutput (ofSimpleGraph orderGraph) (Setoid.ker q) := by
  rw [ofSimpleGraph_orderGraph]
  have h1 : ∀ {P}, PassInOrder (natNetwork orderBit orderBit_comm) ⊥ (σ.map (Quotient.mk ⊥)) P ↔
      P = Setoid.ker q :=
    passInOrder_bot_iff orderDegree_eq (by decide +kernel) (by norm_num) hσ.2 2 h
  refine ⟨fun H hH hH1 k hk => ?_, ?_⟩
  · induction k, hk using Nat.le_induction with
    | base => exact h1.1 hH1
    | succ k _ ih => exact hq.pass_eq (ih ▸ hH.2 k)
  · obtain ⟨P, hP⟩ := exists_pass (natNetwork orderBit orderBit_comm) (Setoid.ker q)
    refine hq.isOutput ⟨_, ⟨hσ.1.map (botEquiv _).symm.injective, fun C => ?_⟩, h1.2 rfl⟩
      (hq.pass_eq hP ▸ hP)
    induction C using Quotient.ind with | _ i
    exact List.mem_map_of_mem (hσ.2 i)

/-- The output of the algorithm depends on the order in which the nodes are considered
(`claim:order`): on some network, the first pass in the order `σ` leads to `P` and in the order `σ'`
to `P'`, whatever the breaking rule and the orders of the later passes, and the modularities
differ. -/
theorem output_depends_on_order : ∃ (G : SimpleGraph (Fin 6)) (σ σ' : List (Fin 6))
    (P P' : Setoid (Fin 6)), IsOrder σ ∧ IsOrder σ' ∧
    (∀ H, IsHierarchy (ofSimpleGraph G) H →
      PassInOrder (ofSimpleGraph G) ⊥ (σ.map (Quotient.mk ⊥)) (H 1) → ∀ k ≥ 1, H k = P) ∧
    (∀ H, IsHierarchy (ofSimpleGraph G) H →
      PassInOrder (ofSimpleGraph G) ⊥ (σ'.map (Quotient.mk ⊥)) (H 1) → ∀ k ≥ 1, H k = P') ∧
    IsOutput (ofSimpleGraph G) P ∧ IsOutput (ofSimpleGraph G) P' ∧
    modularity (ofSimpleGraph G) (Quotient.mk P)
      < modularity (ofSimpleGraph G) (Quotient.mk P') := by
  have hσ : IsOrder [(0 : Fin 6), 1, 2, 3, 4, 5] := by unfold IsOrder; decide
  have hσ' : IsOrder [(3 : Fin 6), 2, 5, 4, 0, 1] := by unfold IsOrder; decide
  have h1 := orderGraph_hierarchy (q := orderFirst) hσ (by decide +kernel)
    (isStable_of_isMax (w' := ![![6, 4], ![4, 4]]) (k' := ![10, 8]) (M' := 18)
      (by unfold Surjective; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel))
  have h2 := orderGraph_hierarchy (q := orderOther) hσ' (by decide +kernel)
    (isStable_of_isMax (w' := ![![10, 3], ![3, 2]]) (k' := ![13, 5]) (M' := 18)
      (by unfold Surjective; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel))
  refine ⟨orderGraph, _, _, _, _, hσ, hσ', h1.1, h2.1, h1.2, h2.2, ?_⟩
  have e₁ := modularity_congr (natNetwork orderBit orderBit_comm)
    (c := Quotient.mk (Setoid.ker orderFirst)) (d := orderFirst) fun i j => Quotient.eq
  have e₂ := modularity_congr (natNetwork orderBit orderBit_comm)
    (c := Quotient.mk (Setoid.ker orderOther)) (d := orderOther) fun i j => Quotient.eq
  rw [ofSimpleGraph_orderGraph, e₁, e₂,
    modularity_natNetwork orderDegree_eq (M := 18) (by decide +kernel) (by norm_num),
    modularity_natNetwork orderDegree_eq (M := 18) (by decide +kernel) (by norm_num)]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  rw [sub_lt_sub_iff, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_add, Nat.cast_lt]
  decide +kernel

end Louvain
