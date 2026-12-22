import Uniform2754CompleteTranslate
import Uniform2754CompleteEnlarge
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {s B : ℕ} {x y : Seed} {a b : Contacts.Path} {t r : Tape} {z : Site}

def opposite (z : Site) := siteAt (-(z.val : ℤ))

theorem Translated.reverse (h : Translated s z a b) : Translated s (opposite z) b a := by
  refine translate ?_ fun i hi => (h i hi).2.symm
  rw [(h s le_rfl).1]
  apply Fin.ext
  simp only [AnyCut.normal,opposite,siteAt,Nat.sub_self,Geometry.size,pow_zero,one_mul]
  omega

theorem swapDir (p : Coins.Pair) (i : ℕ) (h : bitAt t i = bitAt r i) :
    bitAt (swapEnds t p) i = bitAt (swapEnds r p) i := by
  unfold bitAt at *
  simp only [swapEnds,h]

theorem Translated.seed (hs : s ≤ 36) (h : Translated s z (play x) (play y)) (p : Coins.Pair) :
    Translated s z (play (rotate x p)) (play (rotate y p)) := by
  apply translate
  · rw [(sameSeed y p).1 _ (by omega),(sameSeed x p).1 _ (by omega),(h s le_rfl).1]
  exact fun i hi => swapDir (t:=y.2) (r:=x.2) p i (h i hi).2

theorem Translated.target (hs : s ≤ 36) (hB : B ≤ 44)
    (h : Translated s z (goal B t) (goal B r)) (p : Coins.Pair) :
    Translated s z (goal B (swapEnds t p)) (goal B (swapEnds r p)) := by
  apply translate
  · rw [(sameGoal r p hB).1 _ (by omega),(sameGoal t p hB).1 _ (by omega),(h s le_rfl).1]
  exact fun i hi => swapDir (t:=r) (r:=t) p i (h i hi).2

#print axioms Translated.reverse
#print axioms Translated.target
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
