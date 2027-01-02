import Uniform2752NonceOwnerAligned
import Uniform2752NonceMixedAlignment

/-! See ReaderOwnerFocused2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (LocalSeek)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
attribute [local irreducible] Bank.book

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
  {p : P} {b : MachineState} {e : Count.Snapshot p} {U : Prop}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem Receipt.At.focused (al : l.At s w m q z) (fit : s.Fits D w)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu) (pos : l.x.p = p)
    (start : LocalSeek p (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result l.x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (ok : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros s.seed s.hash p) s.hash b U = some e)
    (seen : ∀ o t i, e.present o t i → ExaminedRank s.menu s.seed s.hash p o t i) :
    Count.AlignedOffer e (Count.vectorAt p (ordinaryZeros s.seed s.hash p) s.hash) l.x l.i := by
  subst p
  obtain ⟨_,_,_,_,_,_,g,f,att,_,keep⟩ := fit
  rw [← al.sk] at att
  rw [← al.hash] at keep
  have seen' : ∀ o t i, e.present o t i →
      ExaminedRank (f.menu s.menu s.hash) s.seed s.hash l.x.p o t i := seen
  have yes := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved att keep hb fixed ok True.intro seen'
  obtain ⟨a,pair⟩ := l.offer.mixedAt start high yes
  refine ⟨⟨a,b,e.after,pair,?_⟩,fun o t i mem k =>
    examinedVector att keep hb (seen' o t i mem) k⟩
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at ok
  obtain ⟨n,_,eq⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome ok
  rw [← eq]
  rfl

#print axioms Receipt.At.focused
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
