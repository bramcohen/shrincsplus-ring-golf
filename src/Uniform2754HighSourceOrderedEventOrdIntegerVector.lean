import Uniform2754HighSourceOrderedEventOrdIntegerMiss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable {D : ℕ} (a : Miss D) (rs : List (Days4 D))

def block (h : 0 < D) : Marker.Block := ⟨rs.map (schedule h),a.fees h⟩

def denom (D m : ℕ) := D^4 * ((2*D)^4)^m

def scaled (S : Res) (i : ℕ) := a.units S [0,1,2,3] * coeff S rs i

theorem scaled_eq (h : 0 < D) (S : Res) (i : ℕ) :
    (block a rs h).coeff S i = (scaled a rs S i : ℚ) / denom D rs.length := by
  simp only [block,Block.coeff,Miss.feeProduct_eq,polynomial_eq,scaled,denom,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_div_comm]
  rfl

theorem vector_eq (S : Res) (B : ℕ) :
    vector B (rs.length+1) (scaled a rs S) =
      a.units S [0,1,2,3] * markerWord S B rs := by
  simp only [markerWord_eq,vector,scaled,mul_assoc,mul_sum]

#print axioms scaled_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
