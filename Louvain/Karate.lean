module

public import Louvain.Compute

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

/-- The links of the Karate Club, the nodes being numbered from `0`. -/
def karateLinks : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (0, 11), (0, 12),
   (0, 13), (0, 17), (0, 19), (0, 21), (0, 31), (1, 2), (1, 3), (1, 7), (1, 13), (1, 17), (1, 19),
   (1, 21), (1, 30), (2, 3), (2, 7), (2, 8), (2, 9), (2, 13), (2, 27), (2, 28), (2, 32), (3, 7),
   (3, 12), (3, 13), (4, 6), (4, 10), (5, 6), (5, 10), (5, 16), (6, 16), (8, 30), (8, 32), (8, 33),
   (9, 33), (13, 33), (14, 32), (14, 33), (15, 32), (15, 33), (18, 32), (18, 33), (19, 33),
   (20, 32), (20, 33), (22, 32), (22, 33), (23, 25), (23, 27), (23, 29), (23, 32), (23, 33),
   (24, 25), (24, 27), (24, 31), (25, 31), (26, 29), (26, 33), (27, 33), (28, 31), (28, 33),
   (29, 32), (29, 33), (30, 32), (30, 33), (31, 32), (31, 33), (32, 33)]

/-- The weights of the network: `1` for each link. -/
def karateWeight (i j : Fin 34) : ℕ :=
  if (i.val, j.val) ∈ karateLinks ∨ (j.val, i.val) ∈ karateLinks then 1 else 0

/-- The links of each node, as the binary digits of a number: the digit `j` of the number of `i` is
the weight of the link between `i` and `j`. -/
def karateDigits : Fin 34 → ℕ :=
  ![2150252030, 1076502669, 4697629579, 12423, 1089, 66625, 65585, 15, 13958643717, 8589934596, 49,
    1, 9, 8589934607, 12884901888, 12884901888, 96, 3, 12884901888, 8589934595, 12884901888, 3,
    12884901888, 13589544960, 2315255808, 2172649472, 9126805504, 8615100420, 10737418244,
    12960399360, 12884902146, 13203668993, 12361974020, 8537301760]

/-- The weights read from the binary digits, which the kernel computes with. -/
def karateBit (i j : Fin 34) : ℕ := karateDigits i / 2 ^ j.val % 2

theorem karateWeight_eq_bit : ∀ i j, karateWeight i j = karateBit i j := by decide +kernel

theorem karateBit_comm : ∀ i j, karateBit i j = karateBit j i := by decide +kernel

theorem karateWeight_comm (i j : Fin 34) : karateWeight i j = karateWeight j i := by
  rw [karateWeight_eq_bit, karateWeight_eq_bit, karateBit_comm]

/-- The network of the Karate Club. -/
def karate : Network (Fin 34) := natNetwork karateWeight karateWeight_comm

theorem karate_eq : karate = natNetwork karateBit karateBit_comm :=
  Network.ext (funext fun i => funext fun j => congrArg Nat.cast (karateWeight_eq_bit i j))

/-- The degrees of the nodes. -/
def karateDegree : Fin 34 → ℕ :=
  ![16, 9, 10, 6, 3, 4, 4, 4, 5, 2, 3, 1, 2, 5, 2, 2, 2, 2, 2, 3, 2, 2, 2, 5, 3, 3, 2, 4, 3, 4, 4, 6,
    12, 17]

theorem karateDegree_eq : ∀ i, karateDegree i = ∑ j, karateBit i j := by decide +kernel

/-- The labels at the end of the first phase, on the network of the club. -/
def karateLabels : List ℕ :=
  [21, 21, 12, 12, 10, 16, 16, 12, 32, 12, 10, 21, 12, 12, 32, 32, 16, 21, 32, 21, 32, 21, 32, 25,
    25, 25, 32, 25, 25, 32, 32, 25, 32, 32]

/-- The communities of the first pass, numbered from `0` in the order of their labels. -/
def karateFirst : Fin 34 → Fin 6 :=
  ![3, 3, 1, 1, 0, 2, 2, 1, 5, 1, 0, 3, 1, 1, 5, 5, 2, 3, 5, 3, 5, 3, 5, 4, 4, 4, 5, 4, 4, 5, 5, 4,
    5, 5]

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

/-- The first phase on the network of the club, in the order of the nodes: four sweeps, and the
labels `karateLabels`. -/
theorem firstPhase_karate : FirstPhase karate (List.finRange 34)
    ![21, 21, 12, 12, 10, 16, 16, 12, 32, 12, 10, 21, 12, 12, 32, 32, 16, 21, 32, 21, 32, 21, 32, 25,
      25, 25, 32, 25, 25, 32, 32, 25, 32, 32] := karate_eq ▸
  firstPhase_of_mem_runs (k := karateDegree) (M := 156) (L := karateLabels) karateDegree_eq
    (by decide +kernel) (by norm_num) 4 (mem_runs_of_runLast _ _ _ (by decide +kernel)) rfl
    (by decide +kernel) (by decide +kernel)

/-- The first phase on the network of the communities of the first pass: one sweep. -/
theorem firstPhase_karate₁ : FirstPhase (natNetwork karateWeight₁ karateWeight₁_comm)
    (List.finRange 6) ![2, 3, 2, 3, 4, 5] :=
  firstPhase_of_mem_runs (k := ![6, 29, 10, 33, 24, 54]) (M := 156) (L := [2, 3, 2, 3, 4, 5])
    (by decide +kernel) (by decide +kernel) (by norm_num) 1
    (mem_runs_of_runLast _ _ _ (by decide +kernel)) rfl (by decide +kernel) (by decide +kernel)

/-- No move improves the modularity of the communities of the second pass. -/
theorem isLocalMax_karate₂ :
    IsLocalMax (natNetwork karateWeight₂ karateWeight₂_comm) (id : Fin 4 → Fin 4) := by
  have h : IsLocalMax (natNetwork karateWeight₂ karateWeight₂_comm) (label (List.range 4)) :=
    (isLocalMax_natNetwork_iff (k := ![16, 62, 24, 54]) (M := 156) (by decide +kernel)
      (by decide +kernel) (by norm_num)).2 (by decide +kernel)
  rw [label_range] at h
  exact (isLocalMax_comp (f := (Fin.val : Fin 4 → ℕ)) Fin.val_injective (c := id)).1 h

theorem numCommunities_ker {V : Type*} {n : ℕ} {q : V → Fin n} (hq : Surjective q) :
    numCommunities (Setoid.ker q) = n := by
  rw [numCommunities, Nat.card_congr (Setoid.quotientKerEquivOfSurjective q hq), Nat.card_fin]

/-- **Zachary's Karate Club** (`claim:karate`): with the nodes considered in their order, the first
pass finds `6` communities, the second one leaves `4`, a third one changes nothing, and the
modularity of this output is `0.42` to two decimals. -/
theorem karate_passes : ∃ P₁ P₂ : Setoid (Fin 34),
    PassInOrder karate ⊥ ((List.finRange 34).map (Quotient.mk ⊥)) P₁ ∧ numCommunities P₁ = 6 ∧
    Pass karate P₁ P₂ ∧ numCommunities P₂ = 4 ∧ (∀ P₃, Pass karate P₂ P₃ → P₃ = P₂) ∧
    IsOutput karate P₂ ∧ |modularity karate (Quotient.mk P₂) - 0.42| < 0.005 := by
  classical
  have h₁ : PassInOrder karate ⊥ ((List.finRange 34).map (Quotient.mk ⊥))
      (Setoid.ker karateFirst) := by
    have h := firstPhase_karate.passInOrder
    convert h using 1
    refine Setoid.ext ?_
    simp only [Setoid.ker_def]
    decide +kernel
  have iso₁ : IsIso (aggregate karate (Setoid.ker karateFirst))
      (natNetwork karateWeight₁ karateWeight₁_comm) _ :=
    isIso_aggregate_ker karateFirst_surjective fun a b => by
      change ((karateWeight₁ a b : ℕ) : ℝ) = _
      rw [karateWeight₁_eq, karate_eq]; push_cast; rfl
  have iso₂ : IsIso (aggregate karate (Setoid.ker karateSecond))
      (natNetwork karateWeight₂ karateWeight₂_comm) _ :=
    isIso_aggregate_ker karateSecond_surjective fun a b => by
      change ((karateWeight₂ a b : ℕ) : ℝ) = _
      rw [karateWeight₂_eq, karate_eq]; push_cast; rfl
  have h₂ : Pass karate (Setoid.ker karateFirst) (Setoid.ker karateSecond) := by
    have h := firstPhase_karate₁.pass_of_isIso iso₁
      ⟨List.nodup_finRange 6, List.mem_finRange⟩
    convert h using 1
    refine Setoid.ext fun x y => ?_
    change karateSecond x = karateSecond y ↔
      (![2, 3, 2, 3, 4, 5] : Fin 6 → Fin 6) (karateFirst x) = ![2, 3, 2, 3, 4, 5] (karateFirst y)
    revert x y
    decide +kernel
  have h₃ : IsStable karate (Setoid.ker karateSecond) := by
    have h := iso₂.symm.isLocalMax (Equiv.injective (Equiv.symm
      (Setoid.quotientKerEquivOfSurjective _ karateSecond_surjective))) isLocalMax_karate₂
    have he : ⇑(Setoid.quotientKerEquivOfSurjective _ karateSecond_surjective).symm ∘ id ∘
        ⇑(Setoid.quotientKerEquivOfSurjective _ karateSecond_surjective).symm.symm = id := by
      ext C; simp
    rw [he] at h
    exact h
  have h₁' : Pass karate ⊥ (Setoid.ker karateFirst) :=
    ⟨_, ⟨(List.nodup_finRange 34).map (botEquiv _).symm.injective, fun C => by
      induction C using Quotient.ind with | _ i
      exact List.mem_map_of_mem (List.mem_finRange i)⟩, h₁⟩
  refine ⟨_, _, h₁, numCommunities_ker karateFirst_surjective, h₂,
    numCommunities_ker karateSecond_surjective, fun _ => h₃.pass_eq, h₃.isOutput h₁' h₂, ?_⟩
  rw [modularity_congr karate (d := karateSecond) fun i j => Quotient.eq, karate_eq,
    modularity_natNetwork (k := karateDegree) (M := 156) karateDegree_eq (by decide +kernel)
      (by norm_num)]
  have e₁ : (∑ i, ∑ j, if karateSecond i = karateSecond j then karateBit i j else 0) = 114 := by
    decide +kernel
  have e₂ : (∑ i, ∑ j, if karateSecond i = karateSecond j then karateDegree i * karateDegree j
      else 0) = 7592 := by decide +kernel
  rw [e₁, e₂, abs_lt]
  norm_num

end Louvain
