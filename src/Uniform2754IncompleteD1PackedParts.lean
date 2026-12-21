import Uniform2754IncompleteSideDigits
import Uniform2754IncompleteD1CellCheck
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

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Packed
set_option exponentiation.threshold 4096

def termRows (M : ℕ → ℚ≥0) (q : ℕ) (F : ℕ → ℚ≥0) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, r => _root_.Uniform2754.D1.Packed.Terms M q (n+2) (r%8) (r/8) (F (n+2)) ∧
    termRows M q F n (r/2^(3+420*(r%8)))

theorem packedParts (M : ℕ → ℚ≥0) (A : ℚ≥0) (q : ℕ) (F : ℕ → ℚ≥0)
    (n a r : ℕ)
    (bound : ∀ t < n, M (t+2) * A ≤ (digit 352 (n-1-t) a : ℚ≥0))
    (rows : termRows M q F n r) :
    _root_.Uniform2754.D1.Packed.Inputs M A q F n a r := by
  induction n generalizing a r with
  | zero => trivial
  | succ n ih =>
    rw [_root_.Uniform2754.D1.Packed.Inputs]
    rw [termRows] at rows
    refine ⟨?_,rows.1,ih _ _ ?_ rows.2⟩
    · simpa only [_root_.Uniform2754.SideEval.Wide.digit,Nat.add_sub_cancel,Nat.sub_self,zero_mul,pow_zero,Nat.div_one]
        using bound n (Nat.lt_succ_self n)
    · intro t ht
      have e : n+1-1-t = 1+(n-1-t) := by omega
      have h := bound t (by omega)
      rw [e,_root_.Uniform2754.SideEval.Wide.digit,add_mul,one_mul,pow_add,← Nat.div_div_eq_div_mul] at h
      exact h

#print axioms packedParts
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
