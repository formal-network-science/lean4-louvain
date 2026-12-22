module

public import Louvain.Links

/-! # Local maxima on networks with self-loops

The networks of communities have self-loops. On such a network the first phase can leave a node in a
community that it would gain to leave: the first phase only considers the communities of its
neighbours, and none of them may be better, while a community of its own is. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- A network of seven nodes and fifteen links. -/
def loopGraph : SimpleGraph (Fin 7) := graphOfLinks 7
  [(0, 1), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5),
   (4, 5), (4, 6), (5, 6)]

/-- The weights of `loopGraph`. -/
def loopBit : Fin 7 → Fin 7 → ℕ := bitWeight ![98, 125, 50, 50, 110, 95, 51]

/-- The communities of `loopGraph` after the first pass. -/
def loopFirst : Fin 7 → Fin 3 := ![0, 0, 1, 2, 1, 2, 0]

/-- The weights of the network of the communities of `loopFirst`. -/
def loopWeight₁ : Fin 3 → Fin 3 → ℕ := ![![6, 3, 4], ![3, 2, 3], ![4, 3, 2]]

theorem loopBit_comm : ∀ i j, loopBit i j = loopBit j i := by decide +kernel

theorem loopWeight₁_comm : ∀ a b, loopWeight₁ a b = loopWeight₁ b a := by decide +kernel

theorem loopDegree_eq : ∀ i, (![3, 6, 3, 3, 5, 6, 4] : Fin 7 → ℕ) i = ∑ j, loopBit i j := by
  decide +kernel

theorem loopFirst_surjective : Surjective loopFirst := by unfold Surjective; decide +kernel

theorem loopWeight₁_eq : ∀ a b, loopWeight₁ a b
    = ∑ i with loopFirst i = a, ∑ j with loopFirst j = b, loopBit i j := by
  decide +kernel

theorem ofSimpleGraph_loopGraph : ofSimpleGraph loopGraph = natNetwork loopBit loopBit_comm :=
  ofSimpleGraph_graphOfLinks loopBit_comm (by decide +kernel)

open scoped Classical in
/-- An individual move can improve the modularity at the end of the first phase of a later pass,
where the nodes have self-loops (`claim:phase1`): on `loopGraph`, the second pass puts all the
communities of the first pass together, and nothing changes after it, but the modularity grows, from
`0` to `11/450`, when one of these communities is put on its own again. -/
theorem exists_pass_isolate_lt : ∃ (G : SimpleGraph (Fin 7)) (P₁ P₂ : Setoid (Fin 7)) (i : Fin 7),
    Pass (ofSimpleGraph G) ⊥ P₁ ∧ Pass (ofSimpleGraph G) P₁ P₂ ∧ IsOutput (ofSimpleGraph G) P₂ ∧
    modularity (ofSimpleGraph G) (Quotient.mk P₂) < modularity (ofSimpleGraph G)
      (fun v => if P₁ v i then none else some (⟦v⟧ : Quotient P₂)) := by
  let one : Fin 7 → Fin 1 := fun _ => 0
  have h₁ : Pass (natNetwork loopBit loopBit_comm) ⊥ (Setoid.ker loopFirst) :=
    ⟨_, ⟨(List.nodup_finRange 7).map (botEquiv _).symm.injective, fun C => by
      induction C using Quotient.ind with | _ i
      exact List.mem_map_of_mem (List.mem_finRange i)⟩,
      (passInOrder_bot_iff loopDegree_eq (M := 30) (by decide +kernel) (by norm_num)
        List.mem_finRange 1 (by decide +kernel)).2 rfl⟩
  have h₂ : Pass (natNetwork loopBit loopBit_comm) (Setoid.ker loopFirst) (Setoid.ker one) := by
    have hc : FirstPhase (natNetwork loopWeight₁ loopWeight₁_comm) (List.finRange 3) fun _ => 2 :=
      firstPhase_of_mem_runs (k := ![13, 8, 9]) (M := 30) (L := [2, 2, 2]) (by decide +kernel)
        (by decide +kernel) (by norm_num) 1 (mem_runs_of_runLast _ _ _ (by decide +kernel)) rfl
        (by decide +kernel) (by decide +kernel)
    have h := hc.pass_of_isIso (isIso_aggregate_natNetwork (hw := loopBit_comm)
      (hw' := loopWeight₁_comm) loopFirst_surjective loopWeight₁_eq)
      ⟨List.nodup_finRange 3, List.mem_finRange⟩
    convert h using 1
    exact Setoid.ext fun x y => ⟨fun _ => rfl, fun _ => rfl⟩
  have h₃ : IsStable (natNetwork loopBit loopBit_comm) (Setoid.ker one) :=
    isStable_of_isMax (w' := fun _ _ => 30) (k' := fun _ => 30) (M' := 30)
      (fun a => ⟨0, Subsingleton.elim _ _⟩) (by decide +kernel) (fun _ _ => rfl) (by decide +kernel)
      (by decide +kernel) (by norm_num) (by decide +kernel)
  refine ⟨loopGraph, Setoid.ker loopFirst, Setoid.ker one, 0, ?_⟩
  rw [ofSimpleGraph_loopGraph]
  refine ⟨h₁, h₂, h₃.isOutput h₁ h₂, ?_⟩
  have e₁ := modularity_congr (natNetwork loopBit loopBit_comm)
    (c := Quotient.mk (Setoid.ker one)) (d := one) fun i j => Quotient.eq
  let two : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 1, 0]
  have e₂ := modularity_congr (natNetwork loopBit loopBit_comm)
    (c := fun v => if Setoid.ker loopFirst v 0 then none
      else some (⟦v⟧ : Quotient (Setoid.ker one))) (d := two) fun i j => by
    have hall : ∀ u v : Fin 7, (⟦u⟧ : Quotient (Setoid.ker one)) = ⟦v⟧ := fun u v =>
      Quotient.sound rfl
    have hker : ∀ v, Setoid.ker loopFirst v 0 ↔ two v = 0 := by
      intro v; change loopFirst v = loopFirst 0 ↔ _; revert v; decide
    have htwo : ∀ u v, two u = two v ↔ (two u = 0 ↔ two v = 0) := by decide
    simp only [hker, htwo i j]
    by_cases hi : two i = 0 <;> by_cases hj : two j = 0 <;> simp [hi, hj, hall i j]
  rw [e₁, e₂, modularity_natNetwork loopDegree_eq (M := 30) (by decide +kernel) (by norm_num),
    modularity_natNetwork loopDegree_eq (M := 30) (by decide +kernel) (by norm_num)]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  rw [sub_lt_sub_iff, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_add, Nat.cast_lt]
  decide +kernel

end Louvain
