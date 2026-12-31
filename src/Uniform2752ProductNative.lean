import Uniform2752ProductReadout

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2752ProductFold (row)
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

def tests (q u : Nat) (A : Nat → PairBank) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let full := checkRange 0 (numStates n)
  (List.range 12).all (fun j => full (checkWellFormedAt q S j (A j))) &&
  (List.range 11).all (fun j => full (checkStepAt q u n (rad q u) (row u q)
    S sharedEBank panelOnes panelMask j (A j) (A (j+1)))) &&
  full (checkGuardAt q S (fees q) (A 11))

theorem native_le (q u : Nat) (hq : 6 ≤ q) (A : Nat → PairBank)
    (ok : tests q u A = true) (j : Nat) (hj : j ≤ 11) (s : Mix.State)
    (hs : Supported q j s) (r : Nat) (hr : r ≤ 48) :
    first q u j s r ≤ pageOf q (min q 9) A j s r := by
  unfold tests at ok
  dsimp only at ok
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hb
  have inv := checkRankInvOf_ok (min q 9) (by omega) (by omega)
  have R := receiptOfCellChecks (q := q) (u := u) (capN := min q 9)
    (rad := rad q u) (quota := row u q) (sBank := stateByRankOf (min q 9))
    (gBank := fees q) (eBank := sharedEBank) (bankAt := A) rfl inv
    (fun i hi => List.all_eq_true.mp hw i (List.mem_range.mpr (by omega)))
    (fun i hi => List.all_eq_true.mp ht i (List.mem_range.mpr hi)) hg
  exact least (receiptExactOf R) j hj s hs r hr

theorem native_bounds (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (hq : 6 ≤ i.val+1) (A : Nat → PairBank)
    (ok : tests (i.val+1) (Event.width k) A = true) :
    let D := cell k i hk (by omega)
    let V := pageOf (i.val+1) (min (i.val+1) 9) A
    let m := M (i.val+1) (Event.width k) V
    let f := F (i.val+1) k V
    D.meanRoot ≤ m ∧ D.feeRoot ≤ f ∧ D.diagRoot ≤ min (m/2) f := by
  refine readout k i hk (by omega) (pageOf (i.val+1) (min (i.val+1) 9) A) ?_
  intro j hj r hr
  exact native_le _ _ hq A ok 0 (by decide) _ (hroot_of_lt8 j hj) r (by omega)

#print axioms native_le
#print axioms native_bounds
end
end Uniform2754.ChainDetailed.Product.Generated
