import Uniform2752NonceTrialStep
import R9aPaymentReply2752

/-! Prior sign at the banked first scan. ReaderInstalledProducer2752 §3. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem trialWriterB {K : Type} (w : Trial K) (b : PanelData w) {u : ℕ}
    (ag : w.Agree u) (active : w.Active u)
    (panel : ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k,es),rel) →
      ∃ pair tree, ∃ d : w.InstalledAt b m pair tree,
        w.FieldsAtReturn b es m rel d.plan)
    (sign : IsSign w.p w.tree w.x u) : w.Agree (u+1) := by
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,kept⟩ := active m k es rel node
  obtain ⟨pair,tree,d,fields⟩ := panel m k es rel node
  have prep := w.preparedB b es m rel d fields
  apply trialNext w ag
  rw [node]
  apply (LogStep.sign_step programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  exact (w.replyB b es m rel physicalBootGoal prep out kept).trans out.symm

#print axioms trialWriterB
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
