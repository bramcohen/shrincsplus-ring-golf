import Uniform2752NonceMixedReached
import Uniform2752NonceFocusedReplay

/-! NonceMixedAlignment2752. Identify the paired endpoint of a successful observation. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Issue (ownerStop Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.PM (Zeros)
open Uniform2752.Reader.Prep.Measure.Owner (At)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt Snapshot)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {x : Paid} {v t b : MachineState} {g : Hash} {U : Prop}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem observedEndpoint {p : Place} {z : Zeros p} {e : Snapshot p} {j : MachineState} {n : ℕ}
    (yes : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p z g b U = some e)
    (path : Prefix image (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z g) ownerStop b j n)
    (hit : At _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z g) b n) :
    e = _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint p b j := by
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at yes
  obtain ⟨m,ok,eq⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
  have same := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.hitUnique ok.1 hit
  subst m
  exact eq.symm.trans (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.resultAt p (h := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z g)
    (b := b) (t := j) (n := n) path)

variable {r e : Snapshot x.p}

theorem ReturnedOffer.mixedAt (out : ReturnedOffer x v t)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (yes : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p (physicalZeros x.sk x.h x.p) x.h b U = some e) :
    ∃ a, Live.PairedHit x a b t e.after := by
  obtain ⟨a,j,n,right,pair,back⟩ := out.mixedReturn start high
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector (p := x.p) (physicalZeros x.sk x.h x.p) x.h).symm
    (fun _ pub => _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inl pub))
  rw [observedEndpoint yes right.1 (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.atOne right.1 (backPC back) back.2)]
  exact ⟨a,pair⟩

theorem mixedAlignment (paid : r.ForPaid x) (real : r.Realized x.sk x.h)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (yes : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p (physicalZeros x.sk x.h x.p) x.h b U = some e) :
    r.present = e.present ∧ r.pick = e.pick := by
  obtain ⟨j,n,right,hit,_,present,pick⟩ := mixedReached paid real start high
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector (p := x.p) (physicalZeros x.sk x.h x.p) x.h).symm
    (fun _ pub => _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inl pub))
  rw [observedEndpoint yes right.1 hit]
  exact ⟨present,pick⟩

open OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open CappedWriter (size)
open Channel Channel.Live Installed
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

theorem activeAlignment {V : Type} {d : Installed.Menu V} {S : Loc → BitVec 256} {h : Hash}
    {G : ReaderGateP size Empty V} {D : Finset Query}
    (paid : r.ForPaid x) (real : r.Realized x.sk x.h)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (a : Installed.Attached d S h x.sk G) (keep : Installed.Keeps G D x.h) (hb : Bank.book ⊆ D)
    (fixed : DirectGate.Fixed d)
    (ok : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p (ordinaryZeros S h x.p) h b U = some e)
    (seen : ∀ o t i, e.present o t i → ExaminedRank d S h x.p o t i) :
    r.present = e.present ∧ r.pick = e.pick ∧
    ∀ o t i, e.present o t i → ∀ k, vectorAt x.p (physicalZeros x.sk x.h x.p) x.h o t k i =
      vectorAt x.p (ordinaryZeros S h x.p) h o t k i := by
  obtain ⟨pres,pick⟩ := mixedAlignment paid real start high
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved a keep hb fixed ok True.intro seen)
  exact ⟨pres,pick,fun o t i mem k => examinedVector a keep hb (seen o t i mem) k⟩

#print axioms observedEndpoint
#print axioms ReturnedOffer.mixedAt
#print axioms mixedAlignment
#print axioms activeAlignment
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
