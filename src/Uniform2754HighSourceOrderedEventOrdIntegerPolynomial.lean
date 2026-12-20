import Uniform2754HighSourceOrderedEventOrdIntegerCount
import Uniform2754HighSourceOrderedEventOrdMarkerPolynomial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable {D : ℕ} (S : Res)

def coeff : List (Days4 D) → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | R :: rs, i => point S R 0 * coeff rs i +
      if i = 0 then 0 else point S R 1 * coeff rs (i-1)

theorem polynomial_eq (h : 0 < D) (rs : List (Days4 D)) (i : ℕ) :
    polynomial S (rs.map (schedule h)) i =
      (coeff S rs i : ℚ) / (((2*D:ℕ) : ℚ)^4)^rs.length := by
  induction rs generalizing i with
  | nil => simp [polynomial,single,coeff]
  | cons R rs ih =>
    rw [List.map_cons,polynomial,coeff,List.length_cons,pow_succ']
    by_cases he : i = 0 <;>
      simp only [point_eq,ih,he,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,
        div_mul_div_comm,add_div,add_zero]

theorem coeff_degree (rs : List (Days4 D)) (i : ℕ) (hi : rs.length < i) :
    coeff S rs i = 0 := by
  induction rs generalizing i with
  | nil => simp [coeff,show i ≠ 0 by omega]
  | cons R rs ih =>
    rw [List.length_cons] at hi
    simp [coeff,ih i (by omega),ih (i-1) (by omega)]

#print axioms polynomial_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
