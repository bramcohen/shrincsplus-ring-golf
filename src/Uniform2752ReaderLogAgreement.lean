import Uniform2752ReaderLogBoard
import Uniform2752ReaderAgreement
import Uniform2752ReaderSeedBid

/-! Lift the kept suffix agreement to the actual priced channel.
The exchange leaves the four padding responses unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)


namespace PreparedLeaf
open _root_.Alias29.U2752.Coupled

variable (p : PreparedLeaf) (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (g : Game Answer)
    {q : ℕ} (u : ReaderAtom q) (sk : SecretKey) (T : Hash)
    (clear : Gated.Clear p.board.gates)
    (bk : Background (Gated.families p.board.gates (opened g u))
      (p.board.plan.sheet.background u.2.1) (p.layer g u) sk T)

include clear bk in
theorem padding_eq :
    p.installed a g u sk T padding = p.board.desk.panel.back := by
  have deep : deepAt p.board.base padding = none := p.board.plan.outside (Or.inr rfl)
  have gate := clear padding (Or.inr rfl)
  have nf : ¬ Form padding := fun h => seed_ne_padding h rfl
  have ng : ¬ Gen sk padding := by
    rintro (⟨h,_⟩ | ⟨_,h,_⟩)
    · exact nf (.inl h)
    · exact nf (.inr h)
  have miss : padding ∉ p.freeSet := by
    intro m
    rcases Finset.mem_union.mp m with hd | hg
    · obtain ⟨c,e,_⟩ := (mem_Ndeep _).mp hd
      rw [deep] at e
      contradiction
    · obtain ⟨c,e,_⟩ := (mem_N1 _).mp hg
      rw [gate] at e
      contradiction
  have table : T padding = p.board.desk.panel.back := by
    have e := bk padding deep nf gate ng
    rw [Sheet.background, Sheet.backgroundFor, padding_unframed] at e
    exact e
  refine Eq.trans ?_ table
  unfold installed destS
  apply dest_same
  intro j hj
  have m := (sched (n := q-4) (schema (p.layer g u)).service p.freeSet (p.tree a q) Desk.labels sk
    (uses_schema (schema (p.layer g u)))).inN (Panel.suffix u.2.2) j padding hj
  exact miss (Finset.mem_filter.mp m).1

include clear bk in
theorem priced_agreement (lo : 4 ≤ q)
    (ag : ∀ i ≤ q-4,
      let svc := (schema (p.layer g u)).service (Panel.suffix u.2.2)
      real (machinePrograms SignerLog.sub) sk (p.installed a g u sk T) svc (p.tree a q) i =
        Run svc (p.tree a q) Desk.labels i) :
    ∀ i ≤ q,
      let svc := (p.board.desk.panel.channels u.2.2).responding frame u.2.1 (opened g u)
      let t := ReaderService.priced padding (fun v => (ReaderService.decode (sz := SignerLog.sub.sizes) v).2)
        (machinePrograms SignerLog.sub) a p.coins p.board.pk q
      real (ticketPrograms (machinePrograms SignerLog.sub) (opened g u))
        sk (p.installed a g u sk T) svc t i = (svc.machine t).run Desk.labels i := by
  refine p.board.desk.panel.priced_agreement (machinePrograms SignerLog.sub) sk
    (p.installed a g u sk T) a p.coins p.board.pk Desk.labels u.2.1 (opened g u)
    u.2.2 lo (p.padding_eq a g u sk T clear bk) ?_
  rw [p.board.decoded clear]
  exact ag

end PreparedLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
