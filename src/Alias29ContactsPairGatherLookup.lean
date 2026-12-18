import Alias29ContactsPairGatherCapEq
import Alias29ContactsPairGatherKind
import Alias29ContactsPairMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10900
set_option exponentiation.threshold 3000

abbrev Lookup := Fin 6 → ℕ → ℕ → Bool → Bool → ℕ → ℕ
def Complete (A : Lookup) := ∀ a e l, e+l≤6 → ∀ i o,
  PairLite.agrees (widthAt a) (blockAt a) e l i o (A a e l i o)
def loadField (A : Lookup) (u b k e l : ℕ) (i o : Bool) (tag : Fin 3) (s : ℕ) :=
  let r := A (kindAt u b) e l i o tag.val
  (r >>> (1120*k + 160*s)) % 2^160

theorem fieldTwo (z s k : ℕ) (h : s<7) :
    (z >>> (1120*k+160*s)) % 2^160 =
      unpack (2^160) (unpack (2^1120) z k) s := by
  rw [←PairedMatrix.field_eq,←PairedMatrix.field_eq,PairedMatrix.field,PairedMatrix.field]
  have p : (2:ℕ)^160 ∣ 2^(1120-160*s) := pow_dvd_pow _ (by omega)
  have y : (2:ℕ)^1120 = 2^(160*s)*2^(1120-160*s) := by rw [←pow_add,show 160*s+(1120-160*s)=1120 by omega]
  rw [Nat.shiftRight_eq_div_pow,←pow_mul,←pow_mul]
  conv_rhs => lhs;lhs;arg 2;rw [y]
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ p,Nat.div_div_eq_div_mul,←pow_add]

theorem loadFieldEq (A : Lookup) (h : Complete A) (u b k e l : ℕ) (i o : Bool) (tag : Fin 3)
    (s : ℕ) (v : k+e+l≤6) (w : s≤k+e+l) :
    loadField A u b k e l i o tag s = channel u b k (lanes e l) false i o s tag := by
  let a := kindAt u b
  have z := h a e l (by omega) i o
  have y : A a e l i o tag.val =
      PairLite.get (widthAt a) (blockAt a) e l i o tag.val := by
    fin_cases tag
    · exact z.1.symm
    · exact z.2.1.symm
    exact z.2.2.symm
  have bound (j : ℕ) (r : j≤6-e-l) :
      channelEval (widthAt a) (blockAt a) j (lanes e l) false i o tag 1 < 2^160 :=
    (channelLimit ..).trans_lt (smallAt _ _ (certified a) j e l (by omega) i)
  have t : (2^160:ℕ)^(6-e-l+e+l+1) ≤ 2^1120 := by
    rw [←pow_mul,show 160*(6-e-l+e+l+1)=1120 by omega]
  simp only [loadField]
  rw [fieldTwo _ _ _ (by omega),y,PairLite.get,
    matrixRead _ _ _ _ _ _ _ _ _ _ k (by omega) (by decide) t bound,
    ←channelCongr (chosen u b)]
  exact readChannel _ _ _ _ _ _ _ _ _ _ ((channelCongr (chosen u b) k (lanes e l) i o tag 1).trans_lt
    (bound k (by omega))) (by simp only [populationSize,lanes,if_true,Bool.false_eq_true,if_false];omega)
#print axioms loadFieldEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
