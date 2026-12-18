import Uniform2754OrdinaryHistoryProbePoolOwners
import Uniform2754OrdinaryHistoryProbeSeamScore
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


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {X : Type} {p : X → Path} {w : Path} {s : Status} {u : ℕ} {key : X → Fin u}
    {T Z D : Finset X} {M N : ℚ} {B : Option Wide.Ticket → Bool → ℚ}

def SelectedGroup (p : X → Path) (w : Path) (T : Finset X) (u : ℕ) (s : Status) (M N : ℚ)
    (B : Option Wide.Ticket → Bool → ℚ) :=
  ∃ d : Fin 4, ((∀ a ∈ T,markAt (p a) w (28+d.val) 0 0) ∧
      ∀ o y,N * B o y = M * rootRate u s d o y) ∨
    (∃ far n,(∀ a ∈ T,scoreHit (p a) w d far n) ∧
      ∀ o y,N * B o y = M * scoreRate u s d far n o y)

theorem selectedGroup (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 M s) (sub : T ⊆ Z)
    (group : SelectedGroup p w T u s M N B)
    (o : Option Wide.Ticket) (hs : D ⊆ T) (hit : ∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w)
    (v0 : Vector11) (t : SampleIndex) :
    Law p (target (futureTargets w v0) t) D (fun y => N * B o y) := by
  have width : ((target (futureTargets w v0) t).site 0).val < u := by
    rw [targetSite v0 t w _ (by decide)];exact hw
  have h := priorHistory v0 t (by decide : 7 ≤ 9) old
  have pay : ∀ g,o=some g → ∀ a ∈ D,g.keeps 32 (p a) (target (futureTargets w v0) t) :=
    fun g hg a ha => (futureKeeps w v0 t 32 le_rfl (p a) g).mpr (hit g hg a ha)
  obtain ⟨d,group⟩ := group
  have f : Reentry.Partial.frame (target (futureTargets w v0) t) (28+d.val) =
      Reentry.Partial.frame w (28+d.val) := by
    rw [Reentry.Partial.frame,Reentry.Partial.frame,Sibling,Sibling,
       targetSite v0 t w _ (by omega),targetDir v0 t w _ (by omega)]
  rcases group with ⟨g,c⟩|⟨far,n,g,c⟩
  · simp only [c]
    apply lawRoot hu width h (hs.trans sub) _ o pay
    intro a ha
    simpa only [markAt,f] using g a (hs ha)
  simp only [c]
  apply lawScore hu width h (hs.trans sub) _ o pay
  intro a ha
  simpa only [scoreHit,Full2754.Positive.stripHit,markAt,f] using g a (hs ha)

#print axioms selectedGroup
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
