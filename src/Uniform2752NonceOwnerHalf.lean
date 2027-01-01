import Uniform2752NonceOwnerCache
import ReaderPhysicalChoice2752

/-! See ReaderOwnerHalf2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Entry)
open Reveal.Opening (Row)
open PathWire (profile observed owner)
open OwnerPath (chosen bit top)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def side (u : Bool) : Fin 2 := if u then 1 else 0

theorem tipEntry {K : Fin 4} {v : MachineState}
    (a : InTree (top (owner K)) v) (R : ℕ) : Entry (chosen R 0 (observed K R v)) := by
  obtain ⟨w,len,reach⟩ := observedList K R 0 (Nat.zero_le _) (if bit R 0 = 0 then false else true)
  have e : ptr v w = chosen R 0 (observed K R v) := by
    rw [reach,chosen]
    split <;> rfl
  rw [← e]
  exact a w (by omega) (by omega)

theorem halfChild (v : MachineState) {p : Word} (ok : Entry p) (u : Bool) :
    Row.half.child v p u = edge (Lower.children v p) u := by
  cases u
  · have eq := TopSeek.word_eq_getWord32 ok.2.2 v 16
    unfold Row.child Row.addr
    simp only [Bool.false_eq_true,if_false,BitVec.add_zero]
    exact eq.symm
  · have eq := TopSeek.word_eq_getWord32 ok.2.2 v 20
    unfold Row.child Row.addr
    rw [BitVec.add_assoc]
    exact eq.symm

#print axioms tipEntry
#print axioms halfChild
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Reveal.Opening (Row)
open PathWire (profile observed)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Snapshot.AtOffer
variable {p : P} {r : Snapshot p} {x : Paid} {v i : MachineState}

theorem ownerExists (p : P) (x : Paid) (eq : x.p = p) :
    ∃ o : Owner p, o.val = x.rowIndex := by
  subst p
  refine ⟨⟨x.rowIndex,?_⟩,rfl⟩
  rw [snapshotSize,← Live.routeHeight_eq,(Live.routeFacts _).2.1]
  exact PathWire.owner_bound x.a (profile x.p)

theorem halfAddress (a : r.AtOffer x v i) (o : Owner p) (row : o.val = x.rowIndex)
    (u : Bool) :
    let t := OwnerCodec.tip x.rowIndex (observed (profile x.p) x.rowIndex v) v
    Row.half.child t (t.getReg .x17) u = r.pointer o (OwnerRead.side u) := by
  let q := OwnerPath.chosen x.rowIndex 0 (observed (profile x.p) x.rowIndex v)
  have ok := OwnerRead.tipEntry (K := profile x.p) a.safe x.rowIndex
  have links := (OwnerRead.TreeEq.tip (K := profile x.p) a.tree x.rowIndex).2
  change Row.half.child v q u = Live.ownerHalf p r.after o.val (OwnerRead.side u)
  unfold q
  rw [OwnerRead.halfChild v ok,row]
  rw [links]
  have pos := a.place
  cases u <;> unfold Live.ownerHalf <;> rw [pos] <;> rfl

theorem quarterLink (a : r.AtOffer x v i) (o : Owner p) (u : Fin 2) (b : Bool) :
    let t := OwnerCodec.tip x.rowIndex (observed (profile x.p) x.rowIndex v) v
    Row.quarter.child t (r.pointer o u) b = Row.quarter.child r.after (r.pointer o u) b := by
  obtain ⟨k,_,eq⟩ := r.pointerLive a.real o u
  dsimp only
  rw [eq]
  exact (a.cache (Cache.halfSlot (r.owner o) u k)).links b

#print axioms ownerExists
#print axioms halfAddress
#print axioms quarterLink
end Snapshot.AtOffer
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
