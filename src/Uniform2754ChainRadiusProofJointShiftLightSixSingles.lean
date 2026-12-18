import Uniform2754ChainRadiusProofJointShiftLightBlank
import Alias29ContactsPairGatherRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset RapidRank _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000

namespace Singles

theorem fit : ∀ k e l : Fin 5, k.val+e.val+l.val ≤ 4 → ∀ v,
    PairLite.freeAt 16 7 k.val (lanes e.val l.val) v 1 (masksEquiv ∅) < 2^160 := by
  decide +kernel

theorem smallCode (k e l : ℕ) (v : Bool) (m : Mask) (h : k+e+l ≤ 4) :
    natCode 16 7 k (lanes e l) ∅ v m 1 < 2^160 := by
  have c := fit ⟨k,by omega⟩ ⟨e,by omega⟩ ⟨l,by omega⟩ h v
  rw [freeAtEq,←natTotal] at c
  exact lt_of_le_of_lt (single_le_sum (f:=fun d => natCode 16 7 k (lanes e l) ∅ v d 1)
    (fun _ _ => Nat.zero_le _) (mem_univ m)) c

def packet (L e l : ℕ) (v : Bool) (a : Fin 4) :=
  PairLite.gathered 16 7 (lanes e l) v (2^160) (2^800) (L-e-l)
    (masksEquiv ∅) (masksEquiv {a})

def atSite (L k e l s : ℕ) (v : Bool) (a : Fin 4) :=
  unpack (2^160) (unpack (2^800) (packet L e l v a) k) s

theorem atSiteEq (L k e l s : ℕ) (v : Bool) (a : Fin 4)
    (h : k+e+l ≤ L) (hL : L ≤ 4) (hs : s ≤ k+e+l) :
    atSite L k e l s v a = unitCoeff 16 7 k (lanes e l) ∅ v {a} s := by
  have fits (j : ℕ) (hj : j+e+l ≤ 4) :
      poly (populationSize j (lanes e l)+1) 1 (unitCoeff 16 7 j (lanes e l) ∅ v {a}) < 2^160 := by
    rw [polyUnit]
    exact smallCode j e l v _ hj
  have mid : unpack (2^800) (packet L e l v a) k =
      natCode 16 7 k (lanes e l) ∅ v {a} (2^160) := by
    rw [packet,gatheredEq]
    refine extract (2^800) (by positivity) (L-e-l+1)
      (fun j => natCode 16 7 j (lanes e l) ∅ v {a} (2^160)) ?_ k (by omega)
    intro j hj
    rw [←polyUnit]
    refine lt_of_lt_of_le (polyDigits _ _ _ (fits j (by omega))) ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    simp only [populationSize,lanes,if_true,Bool.false_eq_true,if_false]
    omega
  rw [atSite,mid,←polyUnit]
  exact polyExtract (fits k (by omega)) (Nat.lt_succ_of_le hs)

def amount (L k e l s : ℕ) :=
  4 * ∑ a : Fin 4, (atSite L k e l s true a + atSite L k e l s false a)

theorem exactPrice (L k e l s : ℕ) (h : k+e+l ≤ L) (hL : L ≤ 4) (hs : s ≤ k+e+l) :
    amount L k e l s =
      ∑ a : Fin 4, 4*(unitCoeff 16 7 k (lanes e l) ∅ true {a} s +
        unitCoeff 16 7 k (lanes e l) ∅ false {a} s) := by
  simp only [amount,atSiteEq _ _ _ _ _ _ _ h hL hs,mul_sum]

#print axioms exactPrice
end Singles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
