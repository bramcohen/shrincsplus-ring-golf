import Alias29ContactsPairBareClaim
import Alias29ContactsPairPrimitive
import Alias29ContactsPairGatherLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11500

theorem facEq (j : ℕ) : PairLite.fac j=j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PairLite.fac,Nat.factorial_succ,ih]
theorem chooseEq (n j : ℕ) : PairLite.choose n j=n.choose j := by
  rw [PairLite.choose,fallLite,facEq,Nat.choose_eq_descFactorial_div_factorial]

variable (A : Lookup) (u b k d e : ℕ) (wide i o : Bool) (tag : Fin 3) (s : ℕ)
theorem highRead (he : e≤d) (hs : s≤k+d) (p : 7≤k+d) :
    PairLite.broad u b k d e wide i tag.val s = estimate u b k d e wide 7 i o tag s := by
  let R := PairLite.basis u b k d e wide i tag.val
  have z : (radix b)^(k+d+1) * vacantEval u b k d e wide i o tag 1 < R := by
    rw [claimEq]
    exact Nat.le_max_left ((radix b)^(k+d+1)*PairLite.Bare.run (starts u b) k d e wide 1 i tag.val + 1) (2^(20*(k+d)+130))
  rw [←vacantRead _ _ _ _ _ _ _ _ _ _ _ _ p he hs z,claimEq]
  apply Eq.trans _ (PairedMatrix.field_eq R _ s)
  rfl

theorem lowRead (h : Complete A) (he : e≤d) (hs : s≤k+d) (p : k+d<7) :
    PairLite.narrow A u b k e (d-e) i o tag.val s =
      channel u b k (lanes e (d-e)) false i o s tag :=
  loadFieldEq A h u b k e (d-e) i o tag s (by omega) (by omega)

theorem kernelRead (h : Complete A) (he : e≤d) (hs : s≤k+d) :
    PairLite.kernel A u b k d e wide i o tag.val s =
      estimate u b k d e wide 7 i o tag s := by
  rw [PairLite.kernel]
  split
  · exact highRead _ _ _ _ _ _ _ _ _ _ he hs (by assumption)
  rename_i y
  have p := not_le.mp y
  cases wide
  · simp only [estimate,Bool.false_eq_true,if_false,bandSpread,decide_eq_false y]
    exact lowRead _ _ _ _ _ _ _ _ _ _ h he hs p
  simp only [estimate,if_true,allSpread,mixChannel,mix,decide_eq_false y,accFast,
    _root_.Alias29.CDF.acc_eq,chooseEq]
  apply sum_congr rfl
  intro j hj
  rw [lowRead _ _ _ _ _ _ _ _ _ _ h (Nat.le_of_lt_succ (mem_range.mp hj)) hs p]
#print axioms kernelRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
