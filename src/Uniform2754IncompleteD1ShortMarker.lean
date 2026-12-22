import Uniform2754IncompleteD1ShortForest
import Uniform2754IncompleteForestCharges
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

variable {q t L b c : ℕ}

theorem shortGap (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t) (top : t ≤ 28)
    (len : L ≤ 8) (level : b ≤ Secondary.height t L) :
    16 * markerGap q t L b ≤ 5 * size b := by
  let h := Secondary.height t L
  have bound : 7 ≤ h := by
    have tiny : ∀ x : Fin 9, Nat.clog 2 x.val ≤ 3 := by decide +kernel
    have x := tiny ⟨L,by omega⟩
    change Nat.clog 2 L ≤ 3 at x
    unfold h Secondary.height
    omega
  have stop : t+11+h ≤ 46 := by unfold h Secondary.height; omega
  have lim : (gapLimit q (t+11+h):ℤ) ≤ 36 := by
    exact_mod_cast Secondary.bound lo hi (by omega : 12 ≤ t+11+h) stop
  have pos := size_pos (h-b)
  have a : markerGap q t L b * size (h-b) ≤ 36 :=
    le_trans (Int.ediv_mul_le _ (show size (h-b) ≠ 0 by omega)) lim
  have scale : size b * size (h-b) = size h := by
    rw [←size_add,Nat.add_sub_of_le level]
  have lb : (128:ℤ) ≤ size h := size_mono bound
  apply le_of_mul_le_mul_right _ (show 0 < size (h-b) by omega)
  rw [mul_assoc,mul_assoc,scale]
  omega

theorem shortNode (lo : 4 ≤ q) (hi : q ≤ 28) (time : 1 ≤ t) (top : t ≤ 28)
    (len : L ≤ 8) (level : b ≤ Secondary.height t L)
    (count : 2 ≤ c) (few : c ≤ L) (r e : ℕ) :
    nodeBill L b c r (markerGap q t L b) e = 0 :=
  Forest.shortRoot _ (shortGap lo hi time top len level) count few r

#print axioms shortNode
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
