import Uniform2754IncompleteD1SweepWord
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

namespace SweepWord

theorem cutDigit (w i n x : ℕ) (hi : i < n) :
    _root_.Uniform2754.SideEval.Wide.digit w i (x % 2^(n*w)) =
      _root_.Uniform2754.SideEval.Wide.digit w i x := by
  have e : n*w = i*w + (n-i)*w := by rw [← Nat.add_mul,Nat.add_sub_of_le hi.le]
  have d : 2^w ∣ (2:ℕ)^((n-i)*w) :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  rw [_root_.Uniform2754.SideEval.Wide.digit,e,pow_add,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ d]
  rfl

theorem cutRead {w s S C x c r : ℕ} (hs : C < s) (hc : c ≤ C) :
    read w s S (x % 2^((C+1)*s*w)) c r = read w s S x c r := by
  unfold read
  split
  · rename_i hr
    have e : c*s+r < (C+1)*s := by
      have := Nat.mul_le_mul_right s hc
      rw [Nat.succ_mul]
      omega
    rw [cutDigit _ _ _ _ e]
  · rfl

#print axioms cutRead
end SweepWord
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
