import SignLogA5MatchKeep2752

/-! See SignLogA5MatchStored2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

theorem WriteAt.frame (d : WriteAt h A c j s u a m p) (z : Word)
    (lo : 0x2060 ≤ z.toNat) (hi : z.toNat < 0x104000) (ne : z ≠ framePtr j) :
    u.getMem z = s.getMem z := by
  have := d.lo
  have := d.hi
  obtain ⟨pos,_,min,max⟩ := d.layout.free d.ptr (by omega) (by omega) d.room
  refine d.out.keepAway z (.inr lo) (by rw [d.ptr]; exact ne) ?_ ?_
  · rw [pos,small (by omega)]
    omega
  · intro i e eq
    have lt := d.out.twinLt i e
    obtain ⟨_,low,_,bound⟩ := d.layout.span (j := j) (by omega) (by omega) lt
    rw [d.layout.oldAddr d.ptr (by omega) (by omega) lt.le] at eq
    have be : (w (A j+32*i)+24).toNat = A j+32*i+24 := by
      change (w (A j+32*i)+w 24).toNat = _
      unfold w
      rw [BitVec.ofNat_add]
      exact small (by omega)
    rw [eq] at hi
    omega

theorem WriteAt.update (d : WriteAt h A c j s u a m p) : Update s u j 1 := by
  have := d.hi
  have := Stores.Owner.Heap.width h
  have next := d.out.x4.trans d.ptr
  refine ⟨by omega,?_,?_,fun z lo hi ne _ => d.frame z (by omega) (by omega) ne⟩
  · have start := d.out.startEq
    rw [TopHash.start,TopHash.start,next,d.ptr] at start
    exact start
  · rw [← slot_eq next,← slot_eq d.ptr,d.out.endEq]

theorem Cell.prior {b : ℕ} (row : Cell A c L s t j b)
    (l : Append.Prior s u b p) (r : Append.Prior t v b p) :
    Cell A (bump c j 1) L u v j b := by
  refine ⟨r.low.trans (row.low.trans l.low.symm),r.high.trans (row.high.trans l.high.symm),
    r.label.trans (row.label.trans l.label.symm),?_,?_⟩
  · rw [r.flag,l.flag,row.flag]
  · intro e lt
    obtain ⟨x,target,one,two⟩ := row.links e lt
    exact ⟨x,target.move (by intro i; unfold bump; split <;> omega) (fun _ hx => hx),
      (l.links e lt).trans one,(r.links e lt).trans two⟩

theorem WriteAt.words (d : WriteAt h A c j s u a m p) (lt : i < c j) :
    PathWire.words u (w (A j+32*i)) = PathWire.words s (w (A j+32*i)) := by
  have prior := d.prior lt
  have add : w (A j+32*i)+8 = w (A j+32*i+8) := by
    change w (A j+32*i)+w 8 = _
    unfold w
    rw [BitVec.ofNat_add]
  rw [PathWire.words,PathWire.words,add,prior.low,prior.high]

theorem Sound.stored (ok : Sound A c L s t) (op : Operands A c j s t)
    (l : WriteAt h A c j s u a m p) (r : WriteAt h A c j t v a m q)
    (first : TwinSpec s a (c j) p) (second : TwinSpec t a (c j) q)
    (left : Spacing h s) (right : Spacing h t) :
    Sound A (bump c j 1) L u v := by
  have lo : 1 ≤ j := Nat.le_of_lt l.lo
  have hi : j < 2*h.count := by have := l.hi; omega
  have eq := ok.book.twins l.ptr r.ptr lo hi first second
  subst q
  obtain ⟨pos,al,_,bound⟩ := l.layout.free l.ptr lo hi l.room
  have pos' := (r.layout.free r.ptr lo hi r.room).1
  have cache := ok.book.cache.move (l.cache L) (r.cache L)
  refine ⟨ok.book.grow lo hi l.room r.room l.update r.update cache (fun _ hx => hx)
    (l.apart left) (r.apart right) ?_,ok.fit.grow (l.apart left) (fun _ lt => l.words lt) ?_⟩
  · intro i lt
    rcases (show i < c j ∨ i = c j by omega) with old|last
    · exact (ok.book.rows j lo hi i old).prior (l.prior old) (r.prior old)
    · subst i
      exact freshMatch l.out r.out pos pos' al bound op l.hi
  · rw [← pos]
    exact storedFit l.out

#print axioms WriteAt.frame
#print axioms WriteAt.update
#print axioms Cell.prior
#print axioms WriteAt.words
#print axioms Sound.stored
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
