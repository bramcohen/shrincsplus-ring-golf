import SignLogA5LiveRows2752

/-! See SignLogA5LiveRows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}


private theorem addAt (b n : ℕ) : w b + w n = w (b+n) := by
  unfold w
  rw [BitVec.ofNat_add]

theorem Cell.packed (row : Cell A c L s t j b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    t.getMem (w b+16) = s.getMem (w b+16) := by
  have at16 : (w b+16).toNat = b+16 := by
    change (w b+w 16).toNat = _
    rw [addAt,small (by omega)]
  obtain ⟨_,_,l,r⟩ := row.links 0 (by decide)
  obtain ⟨_,_,l',r'⟩ := row.links 1 (by decide)
  apply Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.mem_of_halves
  · unfold Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.InMemory
    rw [at16]
    omega
  · rw [at16]
    exact congrArg BitVec.toNat (r.trans l.symm)
  · rw [at16,show b+16+4 = b+4*1+16 by omega]
    exact congrArg BitVec.toNat (r'.trans l'.symm)

theorem Book.frames (a : Book A c L s t) : PairedInventory h c s t := by
  refine ⟨a.left.inv,a.right.inv,?_,?_,?_⟩
  · intro j lo hi
    exact BitVec.eq_of_toNat_eq ((a.right.start j lo hi).trans (a.left.start j lo hi).symm)
  · rintro _ ⟨j,i,lo,hi,lt,rfl⟩
    have row := a.rows j lo hi i lt
    rw [a.left.address lo hi lt.le,PathWire.words,PathWire.words]
    change (t.getMem (w (A j+32*i)),t.getMem (w (A j+32*i)+w 8)) =
      (s.getMem (w (A j+32*i)),s.getMem (w (A j+32*i)+w 8))
    rw [addAt,row.low,row.high]
  · rintro _ ⟨j,i,lo,hi,lt,rfl⟩
    obtain ⟨al,_,_,bound⟩ := a.left.span lo hi lt
    rw [a.left.address lo hi lt.le]
    exact (a.rows j lo hi i lt).packed al bound

theorem Book.tag (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < 2*h.count) (lt : i < c j) :
    TopSeek.label t (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record t j i) = TopSeek.label s (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record s j i) := by
  obtain ⟨al,_,_,bound⟩ := a.left.span lo hi lt
  have value := (a.rows j lo hi i lt).label
  have eq : t.getWord32 (w (A j+32*i+24)) = s.getWord32 (w (A j+32*i+24)) :=
    BitVec.eq_of_toNat_eq value
  have align : (w (A j+32*i)).toNat % 8 = 0 := by rw [small (by omega),al]
  rw [a.right.address lo hi lt.le,a.left.address lo hi lt.le,TopSeek.label,TopSeek.label,
    TopSeek.word_eq_getWord32 align,TopSeek.word_eq_getWord32 align,addAt (A j+32*i) 24,eq]

theorem Book.agree (a : Book A c L s t) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (k : ℕ) : Deep.Agree s t j n k := by
  intro i lt
  have dr := a.tag (j := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source j n) (i := n/2) (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source; omega)
    (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source; omega) (by rw [draw.fromCount]; omega)
  have peer := a.tag (j := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer j n) (i := k+i) (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer; omega)
    (by unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.peer; omega) (by rw [draw.otherCount]; exact lt)
  unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.equal Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.drawn Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner
  rw [dr,peer]

#print axioms Cell.packed
#print axioms Book.frames
#print axioms Book.tag
#print axioms Book.agree
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
