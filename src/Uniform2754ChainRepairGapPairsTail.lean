import Uniform2754ChainRepairGapExactPaid
import Uniform2754ChainRepairGapRootPaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
theorem coeffEnd (m : ℕ) (f : ℕ → ℚ) {k : ℕ} (h : m < k) :
    Envelope.coeff m f k=0 := by
  induction m generalizing f k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k => rw [Envelope.coeff,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem partFeeEnd (k : Fin 3) (g : Fin n → Paired.Status) (b c r h : ℕ) (gt : n < h) :
    partFee k g b c r h=0 := by rw [partFee,coeffEnd _ _ gt,mul_zero,zero_mul]

theorem startEnd (k : Fin 3) {h : ℕ} (gt : n < h) :
    2*initialRate topHist 8 (Event.width k) n h (degreeScale k.val 1)=0 := by
  unfold initialRate initialClosed
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr gt]
#print axioms startEnd
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

