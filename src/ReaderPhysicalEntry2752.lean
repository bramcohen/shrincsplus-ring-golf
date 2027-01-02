import ReaderPhysicalPaired2752
import Uniform2752NonceSnapshotDeep
import Uniform2752NonceScanWords

/-! ReaderPhysicalEntry2752.md. Compare all three reached carries at the original hash. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame_msg)
open Uniform2752.Reader.PM (Away)
open Uniform2752.Reuse.Mask (Addr)

open Uniform2752.Asked (eval_on_calls)
open Uniform2752.GiveUp.Phys.LogCapPrefix (active_i_lt)
open Uniform2752.GiveUp.Phys.LogCapTail (seed_row)
open _root_.Alias29.Contest.SaltWire (seed index)
open _root_.Alias29.U2752.LogCap (answer saltAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages
  (Clean ownerStart startup tailLoaded)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid launchVisit model ReturnedOffer)
open Installed (framedAway)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {x y : Paid} {p : P} {v t : MachineState}
    (same : ∀ q, Away p q → x.h q = y.h q)

include same
theorem cleanUpper {u : Addr} {α : Type} {f : OracleComp HashSpec α}
    (ne : Addr.leaf p ≠ u) (clean : Clean x.h u f) :
    evalWithAnswerFn x.h f = evalWithAnswerFn y.h f := by
  symm
  apply eval_on_calls
  intro q read
  exact (same q (fun eq => ne ((clean q read).2 _ eq))).symm

theorem entryWords (key : x.sk = y.sk) (message : x.m = y.m) (idx : x.i = y.i) :
    x.v = y.v ∧ x.r = y.r ∧ x.a = y.a := by
  have start : x.v = y.v := by
    unfold Paid.v
    rw [← key,← message]
    symm
    apply eval_on_calls
    intro q read
    apply Eq.symm
    apply same
    unfold Away
    rw [(x.started.commonCalls q read).2]
    simp
  have entry : x.entry = y.entry := by unfold Paid.entry; rw [key,message]
  have seedEq : x.h (seed x.entry) = y.h (seed x.entry) := by
    apply same
    unfold Away
    rw [seed_row]
    simp
  refine ⟨start,?_,?_⟩
  · unfold Paid.r
    rw [← entry,← idx,saltAt,saltAt,Uniform2752.Loop.baseOf,Uniform2752.Loop.baseOf,seedEq]
  · unfold Paid.a
    rw [← entry,← idx]
    have hi : x.i < 2^25 := active_i_lt x.scan.live
    have loaded : Uniform2752.Loop.Loaded x.entry x.m := tailLoaded x.sk x.m
    have eq := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) y.h
      (2^25 - 1 - x.i) (by omega)
    rw [show 2^25 - (2^25 - 1 - x.i + 1) = x.i by omega] at eq
    have addr : index x.entry x.h x.i = index x.entry y.h x.i := by unfold index; rw [seedEq]
    unfold answer
    rw [addr,← eq]
    exact same _ (framedAway p _ (by rw [frame_msg]; rfl))

theorem ownerCarryAway (out : ReturnedOffer x v t)
    (stagesEq : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages y) (place : x.p = y.p) :
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result x .ht0 = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result y .ht0 := by
  obtain ⟨_,_,_,_,_,_,launch,cut,_⟩ := out
  have reached := (launchVisit launch).1
  have early : ((_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r3 x.h x.p).2.1 = true ∧
      ((_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r2 x.h x.p).2.1 = true := cut.facts.2.2.1
  have top : (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r3 x.h x.p = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r3 y.h x.p :=
    cleanUpper same (by intro e; cases e) reached.top
  have mid : (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r2 x.h x.p = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r2 y.h x.p := by
    rw [_root_.Uniform2752.SignRows.Stages.r2,_root_.Uniform2752.SignRows.Stages.r2,← top]
    exact cleanUpper same (by intro e; cases e) (reached.middle early.1)
  change (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x).r1 x.h x.p = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages y).r1 y.h y.p
  rw [← stagesEq,← place,_root_.Uniform2752.SignRows.Stages.r1,_root_.Uniform2752.SignRows.Stages.r1,← mid]
  exact cleanUpper same (by intro e; cases e) (reached.bottom early.1 early.2)

theorem modelEntryAway (out : ReturnedOffer x v t)
    (key : x.sk = y.sk) (message : x.m = y.m)
    (idx : x.i = y.i) (place : x.p = y.p) :
    modelEntry x = modelEntry y := by
  obtain ⟨state,salt,digest⟩ := entryWords same key message idx
  have stagesEq : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages x = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages y := by
    unfold _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.stages
    rw [state,salt,digest]
  have target := ownerCarryAway same out stagesEq place
  unfold modelEntry model
  rw [state,salt,digest,place,target]

omit same in
theorem Vectors.controlAway {z : P} {a b : Reading z} {qs rs : List Query}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : ModelTrace a (modelEntry x) qs) (r : ModelTrace b (modelEntry y) rs)
    (out : ReturnedOffer x v t) (hx : x.h = a.2.1) (hy : y.h = b.2.1)
    (key : x.sk = y.sk) (message : x.m = y.m) (idx : x.i = y.i)
    (place : x.p = y.p) (ne : p ≠ z)
    (agree : ∀ q, Away p q → a.2.1 q = b.2.1 q) :
    Vectors.SameControl a b := by
  have eq : modelEntry x = modelEntry y :=
    modelEntryAway (p := p) (fun q h => by rw [hx,hy]; exact agree q h)
      out key message idx place
  rw [← eq] at r
  apply Vectors.controlOfModel left right l r
  intro u hu _
  exact agree u (fun e => ne (Addr.leaf.inj ((l.allowed u hu).2 _ e)))

#print axioms Vectors.controlAway
#print axioms cleanUpper
#print axioms entryWords
#print axioms ownerCarryAway
#print axioms modelEntryAway
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
