import Uniform2754IncompleteD1RouteSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout
open _root_.Uniform2754.SideEval.Wide (digit)
variable {i : Fin 28} {j : Fin 44} {k : Fin 3}

/-- The route partition, integer weights and fee profiles are shared by all degrees. -/
structure RouteTable (i : Fin 28) (j : Fin 44) (k : Fin 3) (n : ℕ) where
  width : ℕ
  scale : ℚ
  positive : 0 < scale
  weight : Fin n → ℕ
  profile : Fin n → RateCounts
  group : RouteCase (i.val+1) j → Fin n
  charge : RouteCase (i.val+1) j → ℚ
  nonneg : ∀ a, 0 ≤ charge a
  size : ∀ b, countSize (profile b) ≤ i.val+1
  room : (1 + ∑ b, weight b) * 9^(i.val+1) < 2^width
  mass : ∀ b, (∑ a ∈ univ.filter (fun a => group a = b), charge a) *
    scale ≤ (weight b : ℚ)
  fees : ∀ d ≤ i.val+1, ∀ a, caseMass k j a * (caseProfile k j a).vector d ≤
    charge a * (profile (group a)).vector d

namespace RouteTable
variable {n : ℕ} (T : RouteTable i j k n)

def word := profileSum univ T.weight T.profile T.width

theorem bound (d : ℕ) (hd : d ≤ i.val+1) :
    (moments j k i d : ℚ) * T.scale ≤
      (d.factorial : ℚ) * digit T.width d T.word * rateScale k j ^ d := by
  refine (mul_le_mul_of_nonneg_right (momentTrace j k i d) T.positive.le).trans ?_
  rw [traceCharges,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (scalePositive k j).le d)
  refine le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun a _ => T.fees d hd a)) T.positive.le) ?_
  exact partitionBound (β:=RouteCase (i.val+1) j) T.charge
    (fun a => (T.profile (T.group a)).vector d) T.nonneg
    univ T.weight T.profile _ _ _ T.positive.le (fun b _ => T.size b)
    T.room T.group (fun _ => mem_univ _) (fun b _ => T.mass b) d (fun _ => le_rfl)

#print axioms bound
end RouteTable
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
