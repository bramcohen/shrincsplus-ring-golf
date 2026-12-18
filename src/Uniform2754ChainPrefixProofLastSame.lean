import Uniform2754ChainPrefixProofQuick
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)





theorem finalOff (i : Fin 4) :
    shortOff b 3 t R i = offAmount b.val false t R i := by
  have h : i.val ≤ 3 := by omega
  simp only [shortOff,if_pos h,offAmount]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj4 := (validAfter i j hj).2
  by_cases v : j=4
  · simp [feeJoin,v]
  simp [feeJoin,cutSpan,v,show j≤3 by omega]

theorem finalCenter : cutCenter b 3 t R = centerDigits b.val t R := by
  simp [cutCenter,cutSpan,centerDigits]

theorem finalGroup (hb : 2 ≤ b.val) (h : ∀ i, t i ≤ cap b.val+1) :
    groupedTerm b 3 u k p m t R = codeTerm u b.val k p m false t R := by
  rw [manualShort b 3 u k p m t R hb h (by intro j _;omega),
    manualEq u b.val k p false t R m h]
  have e (i : Fin 4) : ¬i.val < starts u b.val := by unfold starts;split_ifs <;> omega
  simp only [manual,manualTerm,asked,Paired.ask,perBand,bandRateAt,slotRate,if_neg (e _),
    finalOff,finalCenter]

theorem lastRank (a : Fin (radix b.val)) (x : Masks.Mask) :
    testShort b 3 a x = testRank b.val a x := by
  have h : (fun i : Fin 4 => decide (i.val ≤ 3) && x i) = x := by
    funext j
    simp [show j.val ≤ 3 by omega]
  rw [testShort,h]

theorem lastSigned (d : Mask) (hb : 2 ≤ b.val) :
    (signedTerm b 3 u k p m R d false : ℤ) - signedTerm b 3 u k p m R d true =
    integralCode u b.val k p m false (fixedMask 3 d) R * (if m.Nonempty then 1 else 4) := by
  simp only [signedTerm,integralCode,Nat.cast_sum,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [lastRank,finalGroup b u k p m _ R hb (testBound _ _ _)]
  have sub (v : ℤ) : (sideWeight false v : ℤ) - sideWeight true v = v := by
    simp only [sideWeight,if_true,Bool.false_eq_true,if_false]
    omega
  simp only [Nat.cast_mul,←sub_mul,sub]
  split <;> norm_num <;> ring


variable (i flag : Bool)
def lastEval :=
  ∑ d : Mask, if byFlag i d = flag ∧ fits 3 d then
    natCode u b.val k p (needMask i d) false (fixedMask 3 d) R *
      (if (needMask i d).Nonempty then 1 else 4)
    else 0

theorem lastAdd (hb : 2 ≤ b.val) :
    unsigned b 3 u k i p flag false R =
    unsigned b 3 u k i p flag true R + lastEval b u k p R i flag := by
  rw [unfoldSide,unfoldSide,lastEval,←sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  split
  · let m := needMask i d
    have a := lastSigned b u k p m R d hb
    have eq : integralCode u b.val k p m false (fixedMask 3 d) R =
        (natCode u b.val k p m false (fixedMask 3 d) R : ℤ) := by
      have h := (panelInt u b.val k p m false (fixedMask 3 d) R).trans
        (natEq u b.val k p m false (fixedMask 3 d) R).symm
      exact_mod_cast h
    rw [eq,sub_eq_iff_eq_add'] at a
    exact_mod_cast a
  simp

#print axioms lastAdd
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

