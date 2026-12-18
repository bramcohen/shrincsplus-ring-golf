import Uniform2754ChainRimTransport
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack








theorem topFactor (v : Status) (u : ℕ) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) (k : ℕ) :
    ((factor v u A D n b a x)^k).coeff k =
      ((factor v u A D 0 b a x)^k).coeff k := by
  have top (r : ℚ) :
      ((factor v u A D r b a x)^k).coeff k = (factor v u A D r b a x).coeff 1 ^ k := by
    have deg : (factor v u A D r b a x).natDegree ≤ 1 := by
      simpa using factorDegree v u A D r b a x 1
    simpa using coeff_pow_of_natDegree_le (m := k) deg
  rw [top,top]
  apply congrArg (· ^ k)
  simp only [factor,finsetSum_coeff]
  apply sum_congr rfl
  intro r _
  cases e : r.wide
  · simp only [lineWeight,e,Bool.false_eq_true,if_false]
  have s : still v r = false := by
    cases r <;> first | rfl | cases e
    simp only [still,reduceCtorEq,if_false,Run.atSlot]
    split <;> rfl
  simp [s]

theorem topThree (u : ℕ) (b : Fin 11) (n : ℚ)
    (a : Fin (radix b.val)) (x : Masks.Mask) (k l t : ℕ) :
    (three u b n a x k l t).coeff (k+l+t) = (three u b 0 a x k l t).coeff (k+l+t) := by
  have top (w : ℚ) : (three u b w a x k l t).coeff (k+l+t) =
      ((factor .centered u False False w b a x)^k).coeff k *
      ((factor .pending u True False w b a x)^l).coeff l *
      ((factor .pending u True True w b a x)^t).coeff t := by
    unfold three
    have h := factorDegree .centered u False False w b a x k
    have i := factorDegree .pending u True False w b a x l
    have j := factorDegree .pending u True True w b a x t
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add h i)) j,
      coeff_mul_add_eq_of_natDegree_le h i]
  rw [top,top,topFactor _ _ _ _ n,topFactor .pending _ True False n,topFactor .pending _ True True n]

theorem noTag (u : ℕ) (b : Fin 11) (m : Mask) (k l t : ℕ) :
    splitTag u b m k l t (k+l+t) true = 0 := by
  simp only [splitTag,if_true,axis,topThree u b 2,sub_self,zero_div]

def Sound (s : Marked) (q : ℕ) :=
  s.base.size ≤ q ∧ s.one ≤ s.base.one ∧ s.two ≤ s.base.two ∧ s.three ≤ s.base.three ∧
    s.one ≤ 1 ∧ s.two ≤ 1 ∧ s.three ≤ 1

def Reach (s : Marked) (q n t c : ℕ) :=
  t ≤ n ∧ t ≤ s.base.two ∧ c ≤ s.two ∧ s.two-c ≤ s.base.two-t ∧
    s.base.lit+n+s.base.one+(s.base.two-t) ≤ q

theorem Sound.advance {s : Marked} {q n t c j z : ℕ}
    (h : Sound s q) (r : Reach s q n t c)
    (hj : j ≤ s.base.lit+n) (hz : z ≤ 1) (zs : j=s.base.lit+n → z=0) :
    Sound (s.step j n t c z) q := by
  simp only [Sound,Marked.step,Counts.advance,Counts.size,Reach] at *
  omega

