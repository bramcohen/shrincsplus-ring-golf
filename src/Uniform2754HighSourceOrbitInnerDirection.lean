import Uniform2754HighSourceOrbitDualQuota
import Alias29ContactsPairSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {a w : Path} {i : ℕ}

theorem exactSite (m : markAt a w i 0 1) :
    a.site (i+1)=pairSite (w.site (i+1)) (w.dir i) false := by
  have h : (frame w i).atSite 0 (a.site (i+1)) (1024+1) := m.2.2
  have r := origin w i
  have e : (frame w i).reverse = !(w.dir i) := rfl
  apply Fin.ext
  have l := (a.site (i+1)).isLt
  have g := (w.site (i+1)).isLt
  cases p : w.dir i <;>
    simp only [FrameOf.atSite,orient,e,p,Geometry.same,Bool.false_eq_true,↓reduceIte,
      Geometry.size,pow_zero,one_mul,pairSite,Bool.not_true,Bool.not_false] at h r ⊢ <;> omega

theorem forcedBit (m : markAt a w i 0 1)
    (quiet : (event a w (i+1)).arrival ≠ true) :
    w.dir i ≠ w.dir (i+1) ∧ a.dir (i+1)=w.dir (i+1) := by
  rw [event,exactSite m,innerChoice] at quiet
  cases b : w.dir i <;> cases c : w.dir (i+1) <;> cases d : a.dir (i+1) <;>
    simp [b,c,d,innerEvent,Event.arrival] at quiet ⊢

theorem bitFee (y : Site) (d c : Bool) :
    (∑ b : Bool,Masks.ind ((emit (pairSite y d false) b y c).arrival ≠ true))/2 =
      if d=c then 0 else (1:ℚ)/2 := by
  rw [Fintype.sum_bool,innerChoice,innerChoice]
  cases d <;> cases c <;> norm_num [Masks.ind,innerEvent,Event.arrival]
#print axioms forcedBit
#print axioms bitFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
