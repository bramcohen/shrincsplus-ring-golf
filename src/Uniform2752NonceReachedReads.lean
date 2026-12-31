import Uniform2752NonceTracedReceipt
import ReaderFieldsJoint2752
import SignOwnerPathInputs

/-! See ReaderReachedReads2752 and NonceHeadAssembly2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Compiler
open CappedWriter (Trial)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (Search input result)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer lower)
open PathWire (profile observed lowerNode ownerNode)
open Reveal.Opening (Row half record)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}

theorem Receipt.Shared.row (h : l.Shared r) : l.x.rowIndex = r.x.rowIndex := by
  rw [Paid.rowIndex,Paid.rowIndex,h.word,h.place]

namespace Receipt

def stop (l : Receipt) (k : Layer) := l.r.pr.first (lower k)

def Calls (l : Receipt) : Prop :=
  ∀ k : Layer, ∃ u v, Search l.x l.d l.mid k (input l.x k) u v (l.stop k) ∧
    (l.stop k).getReg .x10 = 1 ∧ (result l.x k).2.1 = true ∧
    SelectedUpper l.x.h k (l.stop k)

theorem callsOf (a : Traced l) : l.Calls := by
  intro k
  obtain ⟨u,v,search,one⟩ := a k
  obtain ⟨_,_,_,_,_,⟨_,upper,_⟩,_⟩ := search.selected one
  exact ⟨u,v,search,one,search.tag.mpr one,upper⟩

def tipAt (l : Receipt) :=
  OwnerCodec.tip l.x.rowIndex (observed (profile l.x.p) l.x.rowIndex l.v) l.v

def replyAt (l : Receipt) := l.x.h (Stores.OwnerOffer.query l.v)

def leftPtr (l : Receipt) := Row.half.sibling l.tipAt (l.tipAt.getReg .x17)
def rightPtr (l : Receipt) := Row.quarter.sibling l.tipAt (half l.tipAt)

def menuWords (u v : MachineState) (p q : Word) : Prop :=
  u.getMem (p+24) = v.getMem (q+24) ∧ u.getMem (p+32) = v.getMem (q+32) ∧
    u.getMem (p+40) = v.getMem (q+40)

theorem menuRecord {u v : MachineState} {p q : Word} (a : menuWords u v p q) :
    record u p = record v q := by
  unfold record
  rw [a.1,a.2.1,a.2.2]

def lowerNonce (l : Receipt) (k : Layer) :=
  Lower.nonce (l.stop k) (Lower.chosen (lower k) (_root_.Alias29.U2752.Signer.Scan.Attached.Route.row l.x.p k) 0
    (l.r.pr.pairs (lower k)))

def lowerLabel (l : Receipt) (k : Layer) :=
  Lower.label (lower k) (_root_.Alias29.U2752.Signer.Scan.Attached.Route.row l.x.p k) (l.r.pr.pairs (lower k)) (l.stop k)

def lowNode (l : Receipt) (k : Lower.Layer) (j : ℕ) :=
  lowerNode l.x.p k (l.r.pr.pairs k) (l.r.pr.first k) j

def ownNode (l : Receipt) (j : ℕ) :=
  ownerNode (profile l.x.p) l.x.rowIndex (observed (profile l.x.p) l.x.rowIndex l.v) l.i j

theorem tipEq (l : Receipt) :
    OwnerCodec.tip l.x.rowIndex
      (observed (_root_.Alias29.U2752.Verifier.Descriptors.profileIndex l.r.a) l.x.rowIndex l.v)
      l.v = l.tipAt := by rw [l.r.idx]; rfl

#print axioms Shared.row
#print axioms callsOf
#print axioms menuRecord
#print axioms tipEq
end Receipt

end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
