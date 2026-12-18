import Uniform2754OrdinaryHistoryProbePoolBill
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


open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide.History2754
variable {X : Type} {p : X → Path} {w a : Path} {s : Status}
    {u b : ℕ} {key : X → Fin u} {T : Finset X} {M : ℚ} (q : Vector11) (t : SampleIndex)

theorem targetSite (w : Path) (k : ℕ) (hk : k ≤ 36) :
    (target (futureTargets w q) t).site k=w.site k :=
  through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 k hk

theorem targetDir (w : Path) (k : ℕ) (hk : k < 36) :
    (target (futureTargets w q) t).dir k=w.dir k := by
  simp only [target,futureTargets,futurePath,if_pos hk]

theorem priorHistory (hb : b ≤ 9) (h : Paired.History p key w T b M s) :
    Paired.History p key (target (futureTargets w q) t) T b M s := by
  refine ⟨?_,?_⟩
  · rw [targetSite q t w (4*b) (by omega)]
    exact h.1
  have e := h.2
  cases s with
  | centered => exact e
  | pending =>
    refine ⟨e.1,fun x hx => ?_⟩
    rw [targetSite q t w 0 (by decide)]
    exact e.2 x hx
  | released i j rad mark =>
    obtain ⟨cap,l,hj,ok,rel,pin⟩ := e
    refine ⟨cap,l,hj,ok,fun x hx => ?_,pin⟩
    rw [Released,targetSite q t w (4*i+j+1) (by omega)]
    exact rel x hx

theorem priorModels {r : Run} (hb : b ≤ 32) (h : Models a w b r) :
    Models a (target (futureTargets w q) t) b r := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [slot,event,targetSite q t w (b+i) (by omega),targetDir q t w (b+i) (by omega)]
  exact h.2 i hi

theorem priorChoice {r : Choice} (h : Choice.Matches a w 28 r) :
    Choice.Matches a (target (futureTargets w q) t) 28 r := by
  refine ⟨priorModels q t (by decide) h.1,?_⟩
  have e := h.2
  cases r with
  | plain => trivial
  | muted i outer bit =>
    obtain ⟨l,hp,hx,hy⟩ := e
    refine ⟨l,hp,?_,?_⟩
    · rw [targetSite q t w (28+i) (by omega),targetDir q t w (28+i-1) (by omega)]
      exact hx
    rw [targetDir q t w (28+i) (by omega)]
    exact hy

#print axioms priorHistory
#print axioms priorChoice
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
