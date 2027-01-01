import SignLogA5MatchInputs2752
import SignLogHeapRuleMatch2752

/-! See SignLogA5MatchStored2752.md. -/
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

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

theorem Layout.oldAddr (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (le : i ≤ c j) : old s i = w (A j+32*i) := by
  rw [old,TopHash.start,ptr]
  exact l.address lo hi le

theorem Layout.free (l : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    TopHash.slot s = w (A j+32*c j) ∧ (A j+32*c j)%8 = 0 ∧
    0x104000 ≤ A j+32*c j ∧ A j+32*c j+32 ≤ 0x800000 := by
  have f := l.inv.cells j lo hi
  have := f.low
  have := f.align
  have := f.count
  have := f.high
  have := f.room room
  rw [← l.start j lo hi]
  refine ⟨BitVec.eq_of_toNat_eq ?_,by omega,by omega,by omega⟩
  rw [slot_eq ptr,small (by omega)]
  omega

theorem Book.equalOld (book : Book A c L s t) (left : s.getReg .x4 = framePtr j)
    (right : t.getReg .x4 = framePtr j) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (lt : i < c j) : equal t a i ↔ equal s a i := by
  have live : PathWire.Occupied h c s (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record s j i) := ⟨j,i,lo,hi,lt,rfl⟩
  have same := book.frames.live.label _ live
  rw [book.left.address lo hi lt.le,PathWire.words,PathWire.words] at same
  rw [equal,equal,book.left.oldAddr left lo hi lt.le,book.right.oldAddr right lo hi lt.le]
  have eq := Prod.mk.inj same
  rw [eq.1,eq.2]

theorem twinUnique (l : TwinSpec s a n p) (r : TwinSpec t a n q)
    (eq : ∀ i < n, equal t a i ↔ equal s a i) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some i =>
      obtain ⟨hi,_,yes⟩ := r
      exact False.elim (l i hi ((eq i hi).mp yes))
  | some i =>
    obtain ⟨hi,prior,yes⟩ := l
    cases q with
    | none => exact False.elim (r i hi ((eq i hi).mpr yes))
    | some k =>
      obtain ⟨hk,before,hit⟩ := r
      rcases lt_trichotomy i k with lt|same|gt
      · exact False.elim (before i lt ((eq i hi).mpr yes))
      · rw [same]
      · exact False.elim (prior k gt ((eq k hk).mp hit))

theorem Book.twins (book : Book A c L s t) (left : s.getReg .x4 = framePtr j)
    (right : t.getReg .x4 = framePtr j) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (l : TwinSpec s a (c j) p) (r : TwinSpec t a (c j) q) :
    p = q :=
  twinUnique l r (fun _ lt => book.equalOld left right lo hi lt)

theorem veto (l : Stored s u a n m p) (r : Stored t v a n m p)
    (same : t.getReg .x26 = s.getReg .x26) : v.getReg .x26 = u.getReg .x26 := by
  rw [l.veto,r.veto,same]

theorem storedFit (l : Stored s u a n m p) : Fit u (TopHash.slot s) := by
  rw [Fit,l.record.lo,l.record.hi]
  exact (Stores.Cached.value_parent a).trans_lt (Stores.Cached.parent_lt a)

#print axioms Layout.oldAddr
#print axioms Layout.free
#print axioms Book.equalOld
#print axioms twinUnique
#print axioms Book.twins
#print axioms veto
#print axioms storedFit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
