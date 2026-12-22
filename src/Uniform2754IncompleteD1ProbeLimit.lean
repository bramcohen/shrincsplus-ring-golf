import Uniform2754IncompleteD1ProbeRoute
import Uniform2754IncompleteD1ProbeCount
import Uniform2754IncompleteD1PriceLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem probeLimit (r : Row) (t i : ℕ) (m : Marks) : probePrice r t i m ≤ 2^52 := by
  have bound (k : ℕ) (check : Check) :
      maskRate (if 8 ≤ t ∧ t < 32 then 8+t%4 else t) t (t == r.last) k check m ≤ 2^52 := by
    let z := m.update k (2^(t%4)) check
    have lim := priceLimit t (t == r.last) (z.active ++ z.retired)
    rw [←rankOracleEq] at lim
    rw [maskRateEq]
    exact lim
  unfold probePrice probeRate
  split
  · exact bound 0 .skip
  split
  · exact bound 0 .join
  exact bound (i-1) .old

theorem pullLimit (r : Row) (t i : ℕ) (ms : List Marks) :
    pullPrice r t i ms ≤ ms.length * 2^52 := by
  unfold pullPrice
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (probeLimit _ _ _ _)

theorem routeLimit (r : Row) (t k h : ℕ) (test : Check) (m : Marks) (i : ℕ)
    (small : m.active.length ≤ 4) : routeProbe r t k h test m i ≤ 2^56 := by
  unfold routeProbe
  apply le_trans (pullLimit _ _ _ _)
  rw [maskRoutes,List.length_map,partitionCount]
  have le : m.active.length.choose h ≤ 2^4 :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) small)
  exact Nat.mul_le_mul_right (2^52) le

#print axioms routeLimit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
