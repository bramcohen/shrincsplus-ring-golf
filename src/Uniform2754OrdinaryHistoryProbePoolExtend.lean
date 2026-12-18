import Uniform2754OrdinaryHistoryProbePoolTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def extendBits (w : Path) (t : ℕ) (f : ℕ → Bool) : Center.Word :=
  fun i => if 36+i.val ≤ t then w.dir (36+i.val) else f (36+i.val)

variable {w : Path} {t i s : ℕ} (f : ℕ → Bool)
theorem extended (lo : 36 ≤ i) (hi : i < 44) :
    Rim.turn (extendBits w t f) i = if i ≤ t then w.dir i else f i := by
  simp only [Rim.turn,dif_pos (show i-36 < 8 by omega),extendBits,Nat.add_sub_of_le lo]

theorem extendsThrough (w : Path) (t : ℕ) (hi : t < 44) :
    Rim.along (extendBits w t f) w (t+1) := by
  intro i lo stop
  rw [extended f lo (by omega),if_pos (by omega)]

theorem extendsIff (w : Path) (t : ℕ) (lo : 36 ≤ t) (hi : s ≤ 44) :
    s ≤ Rim.firstOff (extendBits w t f) w ↔
      ∀ i,t < i → i < s → f i=w.dir i := by
  rw [←Rim.alongIff hi]
  constructor
  · intro h i l r
    have e := h i (by omega) r
    rwa [extended f (by omega) (by omega),if_neg (by omega)] at e
  intro h i l r
  rw [extended f l (by omega)]
  split
  · rfl
  exact h i (by omega) r

theorem extendsOff (w : Path) (t : ℕ) (lo : 36 ≤ t) (l : t < s) (hi : s < 44)
    (g : s ≤ Rim.firstOff (extendBits w t f) w) :
    f s≠w.dir s ↔ Rim.firstOff (extendBits w t f) w=s := by
  rw [Rim.firstIff (by omega) hi.le,Rim.alongIff hi.le,extended f (by omega) hi,
    if_neg (by omega)]
  simp only [g,true_and,ne_of_lt hi,false_or]

#print axioms extendsIff
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
