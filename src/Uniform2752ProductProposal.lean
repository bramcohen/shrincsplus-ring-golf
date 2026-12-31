import Uniform2752ProductQuick

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2752ProductFold (row)
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Uniform2752ProductBorrow (decreasing anti enough step anti_eq step_eq pads originalPads pads_eq)

def packedFast (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (pOnes : ℕ) (j : ℕ) (cBank cur : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let ro := rawOffers q u rad quota j s
    let wtOk := ro.2.all (checkTermFastOk q capN shiftMask3 j s)
    let ap := stepAccFast q u capN rad quota pOnes j cBank s
    let tp := cur.get rnk
    wtOk && decide (ap.1 < R144) &&
    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
    (enough ap.2 tp || step ap.2 tp)
  else true

theorem packedFast_eq : packedFast = checkStepFast := by
  funext q u n mask R Q S o j C A i
  simp only [packedFast, step_eq] <;> rfl

noncomputable section

def back (q u : Nat) : Nat → PairBank
  | 0 => buildGuardBank q (min q 9) (stateByRankOf (min q 9)) (fees q)
      padLoOnes padHiOnes
  | d+1 => buildStepBankFast q u (min q 9) 15 (rad q u) (row u q)
      (stateByRankOf (min q 9)) sharedEBank panelOnes panelMask outPanelMask
      round68 padLoOnes padHiOnes (10-d) (back q u d)

def proposal (q u j : Nat) := back q u (11-j)

def layer (q u : Nat) (A : Nat → PairBank) (j : Nat) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let C := buildContractBank q u n 15 j S sharedEBank panelOnes panelMask (A (j+1))
  checkRange 0 (3 * numStates n) (checkContractMeta q u n j S sharedEBank) &&
  checkRange 0 (numStates n) (packedFast q u n 15 (rad q u) (row u q)
    S panelOnes j C (A j))

def validate (q u : Nat) (A : Nat → PairBank) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let full := checkRange 0 (numStates n)
  (List.range 12).all (fun j => full (quickWell q S j (A j))) &&
  (List.range 11).all (layer q u A) &&
  full (checkGuardAt q S (fees q) (A 11))

theorem validated (q u : Nat) (hq : 6 ≤ q) (A : Nat → PairBank)
    (ok : validate q u A = true) : tests q u A = true := by
  unfold validate at ok
  dsimp only at ok
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hb
  rw [well_exact] at hw
  have inv := checkRankInvOf_ok (min q 9) (by omega) (by omega)
  unfold tests
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hw, ?_⟩, hg⟩
  apply List.all_eq_true.mpr
  intro j hj
  have e := List.all_eq_true.mp ht j hj
  unfold layer at e
  rw [packedFast_eq] at e
  obtain ⟨hm,hf⟩ := Bool.and_eq_true_iff.mp e
  exact checkStepFast_to_checkStep q u (min q 9) 15 (rad q u) (row u q)
    (stateByRankOf (min q 9)) sharedEBank j _ (A j) (A (j+1)) inv rfl hm hf

#print axioms packedFast_eq
#print axioms validated
end
end Uniform2754.ChainDetailed.Product.Generated
