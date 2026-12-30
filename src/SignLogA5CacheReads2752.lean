import SignLogA5MenuCache2752

/-! Turn cache witnesses into common quarter addresses and typed opening reads.
See SignLogA5MenuCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Reveal.Opening (Row record)
open OwnerCodec (bytes)
open Signer.MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {d : Height} {x : Slot d} {L : Finset (Slot d)} {s t : MachineState}

theorem Payload.marks (a : Payload L x s t) :
    record t (addrOf x) = record s (addrOf x) ∧
    (OwnerCodec.bytes (record s (addrOf x))).toNat < 2^121 * 131 ∧
    (OwnerCodec.bytes (record t (addrOf x))).toNat < 2^121 * 131 := by
  have marks := a.mark
  simp only [load,BitVec.add_assoc,Signer.MenuChain.Triple.mk.injEq] at marks
  refine ⟨?_,markBound _ _ a.small,markBound _ _ (by rw [a.mark]; exact a.small)⟩
  unfold record
  have one : t.getMem (addrOf x+24) = s.getMem (addrOf x+24) := marks.1
  have two : t.getMem (addrOf x+32) = s.getMem (addrOf x+32) := marks.2.1
  have three : t.getMem (addrOf x+40) = s.getMem (addrOf x+40) := marks.2.2
  rw [one,two,three]

private theorem word (s : MachineState) (x : Slot d) :
    s.getWord32 (addrOf x+48) = extractWord32 (s.getMem (addrOf x+48)) 0 := by
  have read := quarter_word32 (cell x) s false
  simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at read
  exact read

theorem Payload.nonce (a : Payload L x s t) (q : x.2.val < 20) :
    t.getWord32 (addrOf x+48) = s.getWord32 (addrOf x+48) ∧
    (s.getWord32 (addrOf x+48)).toNat < 5 ∧ (t.getWord32 (addrOf x+48)).toNat < 5 := by
  obtain ⟨eq,lt⟩ := a.meta.1 q
  rw [word,word,eq]
  exact ⟨rfl,lt,lt⟩

theorem Payload.children (a : Payload L x s t) (half : 20 ≤ x.2.val) (j : Bool) :
    ∃ y ∈ L, y.2.val < 20 ∧ Row.quarter.child s (addrOf x) j = addrOf y ∧
      Row.quarter.child t (addrOf x) j = addrOf y := by
  obtain ⟨y,hy,q,left,right⟩ := a.meta.2 half j
  refine ⟨y,hy,q,?_,?_⟩
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell x) s j]
    exact left
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell x) t j]
    exact right

theorem coldStart (l : ColdMenu d s) (r : ColdMenu d t) : Paired (d := d) ∅ s t :=
  empty l.clear r.clear

#print axioms Payload.marks
#print axioms Payload.nonce
#print axioms Payload.children
#print axioms coldStart
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
