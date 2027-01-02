import Uniform2752NonceOwnerJoin
import ReaderPhysicalTrial2752

/-! See ReaderOwnerSupport2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ModelRun)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

structure ReferenceRun {p : P} (B : Reading p) (L : Vectors) (x : Paid) : Prop where
  real : B.2.2.Realized B.1 B.2.1
  joint : ∃ j, ModelRun x j ∧ B.2.2.Returns j
  replay : ∀ o t m, B.2.2.present o t m → ∀ d, PaidVector p x o t d m = L p o t d m

variable {p : P} {B : Reading p} {L : Vectors} {x : Paid}
  {v i : MachineState} {r : Snapshot p}

theorem Snapshot.AtOffer.shot (a : r.AtOffer x v i) : Shot x (x.sk,x.h,r) := by
  obtain ⟨s,t,A,c,hit,view,_⟩ := a.run
  exact ⟨rfl,rfl,a.place,a.real,s,t,i,A,c,hit,view⟩

theorem ReferenceRun.control (ref : ReferenceRun B L x) (a : r.AtOffer x v i) :
    Vectors.SameControl B (x.sk,x.h,r) := by
  obtain ⟨j,run,ret⟩ := ref.joint
  obtain ⟨k,path,other⟩ := a.shot.paid.peer a.place
  rw [run.unique path] at ret
  exact Vectors.controlOfReturn (a := B) (b := (x.sk,x.h,r)) ref.real a.real ret other

theorem ReferenceRun.support (ref : ReferenceRun B L x) (a : r.AtOffer x v i) :
    ∀ o t m, r.present o t m → ∀ d, PaidVector p x o t d m = L p o t d m := by
  intro o t m live
  exact ref.replay o t m (((ref.control a).1 o t m).mpr live)

#print axioms Snapshot.AtOffer.shot
#print axioms ReferenceRun.control
#print axioms ReferenceRun.support
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

theorem Receipt.Shared.referenceCells {l r : Receipt} {p : P} {B : Count.Reading p}
    {L : Count.Vectors} {b : MachineState} {q : Hash}
    (same : l.Shared r) (pos : l.x.p = p)
    (left : Count.ReferenceRun B L l.x) (right : Count.ReferenceRun B L r.x)
    (one : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.Mixed l.x l.i b q) (two : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.Mixed r.x r.i b q) :
    l.PaidCells r := by
  have actual {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid}
      {v i : MachineState} (place : x.p = p)
      (out : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.ReturnedOffer x v i) :
      ∃ A : Count.Snapshot p, A.AtOffer x v i := by
    rw [← place]
    exact Count.snapshotAtOffer out
  obtain ⟨A,a⟩ := actual pos l.offer
  obtain ⟨C,c⟩ := actual (same.place.symm.trans pos) r.offer
  have tree := one.join two l.offer r.offer same.place
  have u := left.control a
  have w := right.control c
  refine same.ownerCells a c ?_ ?_ tree (same.queryOfTree tree)
  · intro o t
    exact (u.2 o t).symm.trans (w.2 o t)
  · intro o t m live d
    have mem := (u.1 o t m).mpr live
    exact (left.replay o t m mem d).trans (right.replay o t m mem d).symm

#print axioms Receipt.Shared.referenceCells
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
