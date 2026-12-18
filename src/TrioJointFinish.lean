import TrioEarlyCompose
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
attribute [local irreducible] shadows
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ)
def usage (c : Fin q) := allowance q (rand D c) false + allowance q (rand D c) true
def charge (c : Fin q) (x : Fin q → Pair) :=
    value D (raw D p x) c false + value D (raw D p x) c true
theorem used (hD : D.card=4) : 64+(∑ c, usage D c)=budget q := by
  rw [←sum_add_sum_compl D]
  have u (c) (hc : c ∈ D) : usage D c=allowance q false false+allowance q false true := by
    simp [usage,rand,hc]
  have v (c) (hc : c ∈ Dᶜ) : usage D c=allowance q true false+allowance q true true := by
    simp [usage,rand,mem_compl.mp hc]
  rw [sum_congr rfl u,sum_congr rfl v,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_compl,Fintype.card_fin,hD,budget]
  norm_num

theorem digits (hq : q=16 ∨ q=17 ∨ q=18) : digitGoal q := by
  intro E hE P hp
  have a (c) (_ : c ∈ univ) : 0 < usage E c := add_pos (positive _ _ _) (positive _ _ _)
  have b (c) (_ : c ∈ univ) :
      umean (Fin q → Pair) (fun x => (charge E P c x)^2) ≤ (usage E c)^2 :=
    addMoment (fun x => value E (raw E P x) c false) (fun x => value E (raw E P x) c true)
      _ _ (positive _ _ _) (positive _ _ _) (centerBound E P c false hq hE hp)
      (centerBound E P c true hq hE hp)
  have c : 0 < ∑ j, usage E j := by
    have h := card_pos.mp (show 0<E.card by omega)
    obtain ⟨j,_⟩ := h
    exact lt_of_lt_of_le (a j (mem_univ j)) (single_le_sum (fun j hj => (a j hj).le) (mem_univ _))
  apply le_trans _ (tripleBudget hq)
  rw [←used E hE]
  apply le_trans _ (addMoment (fun _ : Fin q → Pair => 64) (fun x => ∑ j, charge E P j x)
      64 _ (by norm_num) c (umean_const _ _).le (squareSum _ _ _ a b))
  apply umean_mono
  intro x
  have small (j) : raw E P x j<4194304 := by
    unfold raw
    split
    · exact hp j
    exact digitSmall _
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (group E _ hE small) 2

theorem earlyClosed (i : Fin 31) (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18) :
    earlyGoal i := reduceDigits i hi (digits hq)
theorem jointClosed (i : Fin 31) (hi : layer i=0) (hq : load i=16 ∨ load i=17 ∨ load i=18) :
    jointEstimate i := estimateEarly i hi hq (earlyClosed i hi hq)
theorem chargeFourth :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) + amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) + amount 8 (fourthEarlier 8) + 483421/10^9 :=
  chargeJoint (jointClosed 6 (by decide) (by decide)) (jointClosed 7 (by decide) (by decide))
    (jointClosed 8 (by decide) (by decide))
#print axioms chargeFourth
end Early
end Window
end
end Short2755.Primary.TrioCross
