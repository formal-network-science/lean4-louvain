module

public import Louvain.Karate.FirstPhase
public import Louvain.Karate.Network

/-! # Zachary's Karate Club

W. W. Zachary, *An information flow model for conflict and fission in small groups*, Journal of
Anthropological Research 33 (1977), 452–473. The network of the club has `34` nodes.

With the nodes in their order in Zachary's paper, the first pass partitions them into `6`
communities, the second one leaves `4`, the third one changes nothing, and the modularity is `0.42`
to two decimals (Section 3 and Table 1 of the paper). -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The weights of the network of the communities of the first pass. -/
def karateWeight₁ : Fin 6 → Fin 6 → ℕ :=
  ![![2, 0, 2, 2, 0, 0], ![0, 14, 0, 9, 2, 4], ![2, 0, 6, 2, 0, 0], ![2, 9, 2, 16, 1, 3],
    ![0, 2, 0, 1, 14, 7], ![0, 4, 0, 3, 7, 40]]

/-- The communities of the second pass, numbered from `0` in the order of their labels. -/
def karateSecond : Fin 34 → Fin 4 :=
  ![1, 1, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 1, 1, 3, 3, 0, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3, 2, 2, 3, 3, 2,
    3, 3]

/-- The weights of the network of the communities of the second pass. -/
def karateWeight₂ : Fin 4 → Fin 4 → ℕ :=
  ![![12, 4, 0, 0], ![4, 48, 3, 7], ![0, 3, 14, 7], ![0, 7, 7, 40]]

theorem karateWeight₁_comm : ∀ i j, karateWeight₁ i j = karateWeight₁ j i := by decide +kernel

theorem karateWeight₂_comm : ∀ i j, karateWeight₂ i j = karateWeight₂ j i := by decide +kernel

theorem karateFirst_surjective : Surjective karateFirst := by
  unfold Surjective; decide +kernel

theorem karateSecond_surjective : Surjective karateSecond := by
  unfold Surjective; decide +kernel

theorem karateWeight₁_eq : ∀ a b, karateWeight₁ a b
    = ∑ i with karateFirst i = a, ∑ j with karateFirst j = b, karateBit i j := by
  decide +kernel

theorem karateWeight₂_eq : ∀ a b, karateWeight₂ a b
    = ∑ i with karateSecond i = a, ∑ j with karateSecond j = b, karateBit i j := by
  decide +kernel

/-- The labellings that the first phase can reach in the second pass, in any order. -/
def karateStates : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [2, 1, 2, 3, 4, 5], [0, 3, 2, 3, 4, 5], [0, 1, 0, 3, 4, 5],
    [0, 1, 2, 1, 4, 5], [2, 3, 2, 3, 4, 5], [2, 1, 2, 1, 4, 5], [0, 3, 0, 3, 4, 5],
    [0, 1, 0, 1, 4, 5]]

/-- The second pass on the network of the club, in any order. -/
theorem karate_secondPass {P : Setoid (Fin 34)} :
    Pass (natNetwork karateBit karateBit_comm) (Setoid.ker karateFirst) P ↔
      P = Setoid.ker karateSecond :=
  pass_iff_of_closed karateFirst_surjective karateWeight₁_eq karateWeight₁_comm
    (k' := ![6, 29, 10, 33, 24, 54]) (M' := 156) (by decide +kernel) (by decide +kernel)
    (by norm_num) karateStates (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem numCommunities_ker {V : Type*} {n : ℕ} {q : V → Fin n} (hq : Surjective q) :
    numCommunities (Setoid.ker q) = n := by
  rw [numCommunities, Nat.card_congr (Setoid.quotientKerEquivOfSurjective q hq), Nat.card_fin]

/-- **Zachary's Karate Club** (`claim:karate`): with the nodes considered in their order, the first
pass finds `6` communities, for every breaking rule; the second one leaves `4`, for every order and
breaking rule; the third one changes nothing; and the modularity of this output is `0.42` to two
decimals. -/
theorem karate_passes : ∃ P₁ P₂ : Setoid (Fin 34),
    (∀ P, PassInOrder (ofSimpleGraph karateGraph) ⊥ ((List.finRange 34).map (Quotient.mk ⊥)) P ↔
      P = P₁) ∧ numCommunities P₁ = 6 ∧
    (∀ P, Pass (ofSimpleGraph karateGraph) P₁ P ↔ P = P₂) ∧ numCommunities P₂ = 4 ∧
    (∀ P, Pass (ofSimpleGraph karateGraph) P₂ P ↔ P = P₂) ∧
    IsOutput (ofSimpleGraph karateGraph) P₂ ∧
    |modularity (ofSimpleGraph karateGraph) (Quotient.mk P₂) - 0.42| < 0.005 := by
  rw [ofSimpleGraph_karateGraph]
  classical
  have h₃ : IsStable (natNetwork karateBit karateBit_comm) (Setoid.ker karateSecond) :=
    isStable_of_isMax karateSecond_surjective karateWeight₂_eq karateWeight₂_comm
      (k' := ![16, 62, 24, 54]) (M' := 156) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  have h₁' : Pass (natNetwork karateBit karateBit_comm) ⊥ (Setoid.ker karateFirst) :=
    ⟨_, ⟨(List.nodup_finRange 34).map (botEquiv _).symm.injective, fun C => by
      induction C using Quotient.ind with | _ i
      exact List.mem_map_of_mem (List.mem_finRange i)⟩, karate_firstPass.2 rfl⟩
  refine ⟨_, _, fun P => karate_firstPass, numCommunities_ker karateFirst_surjective,
    fun P => karate_secondPass, numCommunities_ker karateSecond_surjective, fun P => h₃.pass_iff,
    h₃.isOutput h₁' (karate_secondPass.2 rfl), ?_⟩
  rw [modularity_congr (natNetwork karateBit karateBit_comm) (d := karateSecond)
      fun i j => Quotient.eq,
    modularity_natNetwork (k := karateDegree) (M := 156) karateDegree_eq (by decide +kernel)
      (by norm_num)]
  have e₁ : (∑ i, ∑ j, if karateSecond i = karateSecond j then karateBit i j else 0) = 114 := by
    decide +kernel
  have e₂ : (∑ i, ∑ j, if karateSecond i = karateSecond j then karateDegree i * karateDegree j
      else 0) = 7592 := by decide +kernel
  rw [e₁, e₂, abs_lt]
  norm_num

end Louvain
