import Uniform2752NonceTrial
import SignLogBootComplete2752

/-! One real/service transition on the installed trial. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
variable {u : ℕ}

theorem trialNext (ag : w.Agree u)
    (same : ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x u)) :
    w.Agree (u+1) := by
  unfold CappedWriter.Trial.Agree at *
  rw [real_succ,run_succ,ag]
  exact not_not.mp same

theorem trialOther (ag : w.Agree u) (notSign : ¬ IsSign w.p w.tree w.x u)
    (old : ¬ freshAt w u) : w.Agree (u+1) := by
  apply trialNext w ag
  intro diff
  rcases e : Run w.p w.tree w.x u with ⟨⟨raw,es⟩,rel⟩
  rw [e] at diff
  cases raw with
  | done a => exact diff_done programs w.sk w.h w.p w.tree w.x diff
  | sign m k => exact notSign ⟨m,k,es,rel,e⟩
  | ask q k =>
    exact old ⟨q,es,⟨k,rel,e⟩,diff_ask programs w.sk w.h w.p w.tree w.x
      ((show real programs w.sk w.h w.p w.tree u = _ from ag).trans e) diff⟩

theorem trialFresh (coupling : Coupled programs w.sk w.h w.p w.tree w.x w.E w.N)
    (lt : u < w.N) (ag : w.Agree u) (fresh : freshAt w u)
    (off : ¬ (w.E u ∨ seedAt w u)) : w.Agree (u+1) := by
  obtain ⟨q,es,⟨k,rel,e⟩,cache⟩ := fresh
  have ng : ¬ Gen w.sk q := fun g => off (.inr ⟨q,es,⟨k,rel,e⟩,cache,g⟩)
  have answer := coupling u lt ag q k es rel e cache ng (fun h => off (.inl h))
  apply trialNext w ag
  rw [e] at answer ⊢
  intro diff
  apply diff
  change ((k (w.h q), .read q (w.h q) :: es), _) =
    ((k ((cached q es).getD _), .read q ((cached q es).getD _) :: es), _)
  rw [cache,Option.getD_none,← answer]
  rfl

theorem trialWriter (b : PanelData w) (ag : w.Agree u)
    (active : w.Active u)
    (panel : ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) →
      w.Prepared b es m rel)
    (sign : IsSign w.p w.tree w.x u) : w.Agree (u+1) := by
  obtain ⟨m,k,es,rel,atU⟩ := sign
  obtain ⟨z,out,kept⟩ := active m k es rel atU
  apply trialNext w ag
  rw [atU]
  apply (LogStep.sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (w.reply b es m rel physicalBootGoal (panel m k es rel atU) out kept).trans out.symm

#print axioms trialNext
#print axioms trialOther
#print axioms trialFresh
#print axioms trialWriter
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
