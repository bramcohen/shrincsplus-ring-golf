import Uniform2752NonceOwnerFocused

/-! See ReaderOwnerActive2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (LocalSeek PaidKept)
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

def ActiveObservation (s : Source V) (p : P) (y : ℕ) : Prop :=
  ∃ (b : MachineState) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (U : Prop) (e : Count.Snapshot p),
    LocalSeek p y b ∧ Stores.Menu.High (initialState legacy2752 .sign input) b ∧
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros s.seed s.hash p) s.hash b U = some e ∧
    ∀ o t i, e.present o t i → ExaminedRank s.menu s.seed s.hash p o t i

def ReachedObservation (s : Source V) (D : Finset Query) : Prop :=
  ∀ (w : Trial Empty) m z, s.Reached D w m z →
    ∀ q, q = issuedKey w m z → ∀ l : Receipt, l.At s w m q z →
    l.Calls → PaidKept l.x → s.menu.active l.x.p →
      s.ActiveObservation l.x.p (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result l.x .ht0).2.2

theorem ReachedObservation.cells (obs : s.ReachedObservation D)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    s.ReachedPaidCells D := by
  intro w v m n z y left right q e _ l r al ar tl tr pl _ same _
  obtain ⟨b,input,U,E,start,high,ok,seen⟩ :=
    obs w m z left q e l al tl pl (al.active left)
  have carry := al.ownerCarry ar left right hb fixed pack tl tr same
  have a := al.focused left.fit hb fixed rfl start high ok seen
  rw [carry] at start
  have c := ar.focused right.fit hb fixed same.place.symm start high ok seen
  exact same.alignedCells rfl a c

theorem Reached.observedCatalog (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (obs : s.ReachedObservation D) :
    s.CatalogProof D w m z (s.reachedTableBy D paidReceipt) :=
  a.paidCatalog hb fixed pack (obs.cells hb fixed pack)

#print axioms ReachedObservation.cells
#print axioms Reached.observedCatalog
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
