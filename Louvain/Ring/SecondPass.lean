module

public import Louvain.Compute
public import Louvain.Ring.FirstPass
public import Louvain.Ring.GlobalMax

/-! # The ring of cliques: the second pass

The nodes of the second pass are the `30` cliques, on a ring. When they are considered in the order
of the ring, from any clique on, the second pass combines them into groups of two, which is the
global maximum of the modularity, and the third pass changes nothing. In another order, the second
pass can leave cliques alone between groups of two, and the algorithm stops at a partition whose
modularity is not the maximum. -/

@[expose] public section

open Finset Function

namespace Louvain

open Compute

/-- The network of the `30` cliques. -/
def ringNetwork : Network (Fin 30) := natNetwork (n := 30) ringWeight ringWeight_comm

theorem ringDegree : ∀ a : Fin 30, 22 = ∑ b, ringWeight a b := by decide +kernel

theorem ringTotal : 660 = ∑ _a : Fin 30, 22 := by decide +kernel

/-- Turning the ring keeps its links. -/
theorem isIso_shift (s : ZMod 30) : IsIso ringNetwork ringNetwork (Equiv.addRight s) := by
  intro a b
  have h : ∀ a b s : ZMod 30, ringWeight (a + s) (b + s) = ringWeight a b := by
    intro a b s
    simp only [ringWeight, add_left_inj, add_right_comm _ s 1]
  exact congrArg Nat.cast (h a b s)

/-- The results of the cyclic order from the clique `0`: groups of two from `0` or from `29` on. -/
theorem runs_cyclic : ∀ L ∈ runs (n := 30) ringWeight (fun _ => 22) 660 (List.finRange 30)
      (List.range 30),
    (∀ x y : Fin 30, label L x = label L y ↔ x.val / 2 = y.val / 2) ∨
      (∀ x y : Fin 30, label L x = label L y ↔ (x - 29).val / 2 = (y - 29).val / 2) := by
  decide +kernel

theorem isMax_cyclic : ∀ L ∈ runs (n := 30) ringWeight (fun _ => 22) 660 (List.finRange 30)
      (List.range 30), isMax (n := 30) ringWeight (fun _ => 22) 660 L = true := by
  decide +kernel

/-- An order of the cliques that leaves some of them alone: every third clique from `1` on, and
then the others. -/
def skipOrder : List (Fin 30) :=
  (List.finRange 30).filter (fun a => a.val % 3 = 1) ++
    (List.finRange 30).filter (fun a => a.val % 3 ≠ 1)

/-- The communities that this order can give: each clique `3k + 1` joins the clique `3k + 2`, and
the cliques `3k` stay alone. -/
def skipLabel (a : Fin 30) : Fin 30 := if a.val % 3 = 1 then a + 1 else a

theorem firstPhase_skip : FirstPhase ringNetwork skipOrder skipLabel :=
  firstPhase_of_mem_runs ringDegree ringTotal (by decide)
    (L := (List.finRange 30).map fun a => (skipLabel a).val) 1
    (mem_runs_of_runLast _ _ _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : V → ZMod 30}

/-- The names of the cliques, as nodes of the second pass. -/
noncomputable def cliqueEquiv (h : IsRingOfCliques G 30 5 q) : Quotient (Setoid.ker q) ≃ ZMod 30 :=
  Setoid.quotientKerEquivOfSurjective q h.surjective

@[simp]
theorem cliqueEquiv_mk (h : IsRingOfCliques G 30 5 q) (v : V) : h.cliqueEquiv ⟦v⟧ = q v := rfl

open scoped Classical in
theorem isIso_ringNetwork (h : IsRingOfCliques G 30 5 q) :
    IsIso (aggregate (ofSimpleGraph G) (Setoid.ker q)) ringNetwork h.cliqueEquiv := by
  classical
  refine isIso_aggregate_ker (W := Fin 30) (H := ringNetwork) h.surjective fun a b => ?_
  refine (h.sum_sum_weight a b).symm.trans ?_
  congr!

open scoped Classical in
/-- The second pass, when it considers the cliques in the order of the ring, from any clique `s` on,
combines them into groups of two, whichever breaking rule it follows (`claim:ring2`). Here `v k` is
a node of the `k`-th clique after `s`. -/
theorem secondPass (h : IsRingOfCliques G 30 5 q) {s : ZMod 30} {v : ℕ → V}
    (hv : ∀ k < 30, q (v k) = s + k) {P : Setoid V}
    (hP : PassInOrder (ofSimpleGraph G) (Setoid.ker q) ((List.range 30).map fun k => ⟦v k⟧) P) :
    IsPairing q P := by
  obtain ⟨c, hc, rfl⟩ := hP
  have h1 := (isIso_shift (-s)).firstPhase (h.isIso_ringNetwork.firstPhase hc)
  have hσ : (((List.range 30).map fun k => (⟦v k⟧ : Quotient (Setoid.ker q))).map
      h.cliqueEquiv).map (Equiv.addRight (-s)) = (List.finRange 30 : List (Fin 30)) := by
    rw [List.map_map, List.map_map]
    have h2 : ∀ k ∈ List.range 30, ((Equiv.addRight (-s) ∘ h.cliqueEquiv) ∘
        fun k => (⟦v k⟧ : Quotient (Setoid.ker q))) k = ((k : ℕ) : ZMod 30) := by
      intro k hk
      simp [hv k (List.mem_range.1 hk)]
    refine (List.map_congr_left h2).trans ?_
    have h3 : (List.range 30).map (Fin.ofNat 30) = List.finRange 30 := by decide +kernel
    exact h3
  have h1' := (congrArg (fun σ : List (Fin 30) => FirstPhase ringNetwork σ _) hσ).mp h1
  obtain ⟨L, hL, hcL⟩ := FirstPhase.mem_runs ringDegree ringTotal (by decide) isMax_cyclic h1'
  have key : ∀ u w : V, Setoid.ker (fun i => c ⟦i⟧) u w ↔
      label (n := 30) L (q u - s : ZMod 30) = label (n := 30) L (q w - s : ZMod 30) := by
    intro u w
    have h3 : ∀ u : V, label (n := 30) L (q u - s : ZMod 30)
        = ((h.cliqueEquiv (c ⟦u⟧) + -s : ZMod 30) : Fin 30).val := by
      intro u
      have h4 := congrFun hcL (q u - s : ZMod 30)
      rw [← h4]
      have h5 : (Equiv.addRight (-s)).symm (q u - s) = h.cliqueEquiv ⟦u⟧ := by simp
      change ((Equiv.addRight (-s)) (h.cliqueEquiv (c (h.cliqueEquiv.symm
        ((Equiv.addRight (-s)).symm (q u - s))))) : Fin 30).val = _
      rw [h5, Equiv.symm_apply_apply]
      rfl
    rw [h3, h3]
    change c ⟦u⟧ = c ⟦w⟧ ↔ _
    constructor
    · intro h6; rw [h6]
    · intro h6
      exact h.cliqueEquiv.injective (add_right_cancel (Fin.val_injective h6))
  rcases runs_cyclic L hL with h2 | h2
  · exact ⟨s, fun u w => (key u w).trans (h2 _ _)⟩
  · refine ⟨s + 29, fun u w => (key u w).trans ((h2 _ _).trans ?_)⟩
    rw [← sub_sub, ← sub_sub]
    exact Iff.rfl

end IsRingOfCliques

end Louvain
