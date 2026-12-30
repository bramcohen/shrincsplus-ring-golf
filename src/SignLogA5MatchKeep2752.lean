import SignLogA5MatchFresh2752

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

structure WriteAt (h : Height) (A c : ℕ → ℕ) (j : ℕ) (s u : MachineState)
    (a : BitVec 256) (m : ℕ) (p : Option ℕ) : Prop where
  layout : Layout h A c s
  lo : 1 < j
  hi : j < h.count
  ptr : s.getReg .x4 = framePtr j
  room : endAt s j < limitAt s j
  out : Stored s u a (c j) m p

theorem WriteAt.keep (d : WriteAt h A c j s u a m p)
    (z : Word) (region : (0x80000 ≤ z.toNat ∧ z.toNat < 0x100000) ∨ 0x104000 ≤ z.toNat)
    (gap : z.toNat < A j+32*c j ∨ A j+32*c j+32 ≤ z.toNat)
    (away : ∀ i, p = some i → z.toNat ≠ A j+32*i+24) : u.getMem z = s.getMem z := by
  have := Stores.Owner.Heap.width h
  have := d.lo
  have := d.hi
  have frame := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  refine d.out.keepAway z (by omega) (by rw [d.ptr]; intro e; rw [← e] at frame; omega) ?_ ?_
  · rw [slot_eq d.ptr,← (d.layout.inv.cells j (by omega) (by omega)).count,
      d.layout.start j (by omega) (by omega)]
    exact gap
  · intro i e eq
    have lt := d.out.twinLt i e
    obtain ⟨_,_,_,bound⟩ := d.layout.span (j := j) (by omega) (by omega) lt
    apply away i e
    rw [eq,d.layout.oldAddr d.ptr (by omega) (by omega) lt.le]
    change (w (A j+32*i)+w 24).toNat = _
    unfold w
    rw [BitVec.ofNat_add]
    exact small (by omega)

theorem WriteAt.cache (d : WriteAt h A c j s u a m p) (L : Finset (Slot h)) :
    Cache.Keep L s u := by
  have := d.lo
  have := d.hi
  have low := (d.layout.inv.cells j (by omega) (by omega)).low
  rw [d.layout.start j (by omega) (by omega)] at low
  apply Cache.Keep.region
  intro z lo hi
  exact d.keep z (.inl ⟨lo,hi⟩) (by omega) (by intros; omega)

theorem WriteAt.apart (d : WriteAt h A c j s u a m p) (space : Spacing h s) :
    Apart A c h s u j := by
  intro k low high ne i lt r hr
  have := d.lo
  have := d.hi
  obtain ⟨_,min,lim,max⟩ := d.layout.span low high lt
  have f := d.layout.inv.cells j (by omega) (by omega)
  have upto := f.room d.room
  have cnt := f.count
  rw [d.layout.start j (by omega) (by omega)] at cnt
  have far : A k+32*i+8*r < A j ∨ limitAt s j ≤ A k+32*i+8*r := by
    rcases lt_or_gt_of_ne ne with l|g
    · have := d.layout.ordered space low l (by omega)
      omega
    · have := d.layout.ordered space (by omega) g high
      omega
  have pos : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  refine d.keep _ (by omega) (by omega) ?_
  intro x found
  have := d.out.twinLt x found
  omega

theorem WriteAt.prior (d : WriteAt h A c j s u a m p) (lt : i < c j) :
    Append.Prior s u (A j+32*i) (p.map (fun x => A j+32*x)) := by
  have := d.lo
  have := d.hi
  obtain ⟨al,min,_,max⟩ := d.layout.span (j := j) (by omega) (by omega) lt
  let b := A j+32*i
  have older (z : Word) (l : b ≤ z.toNat) (r : z.toNat < b+24) :
      u.getMem z = s.getMem z := by
    unfold b at l r
    exact d.keep z (by omega) (by omega) (by intros; omega)
  have last : u.getMem (w b+24) =
      if p.map (fun x => A j+32*x) = some b then TopTwins.flag (s.getMem (w b+24))
      else s.getMem (w b+24) := by
    split
    next e =>
      have hit : p = some i := by
        cases p with
        | none => simp at e
        | some k =>
          change some (A j+32*k) = some (A j+32*i) at e
          have := Option.some.inj e
          rw [show k = i by omega]
      have changedWord := d.out.twin i hit
      rw [d.layout.oldAddr d.ptr (by omega) (by omega) lt.le] at changedWord
      exact changedWord
    next miss =>
      have pos : (w b+24).toNat = A j+32*i+24 := by
        change (w (A j+32*i)+w 24).toNat = _
        unfold w
        rw [BitVec.ofNat_add]
        exact small (by omega)
      refine d.keep _ (by omega) (by omega) ?_
      intro k e eq
      apply miss
      rw [e,show k = i by omega]
      rfl
  obtain ⟨l,r⟩ := halves s al max 24 (.inr rfl)
  obtain ⟨l',r'⟩ := halves u al max 24 (.inr rfl)
  refine ⟨older _ (by rw [small (by omega)]; exact le_rfl)
    (by rw [small (by omega)]; unfold b; omega),?_,?_,?_,?_⟩
  · apply older <;> rw [small (by omega)] <;> unfold b <;> omega
  · unfold read
    rw [l,l']
    change (extractWord32 (u.getMem (w b+24)) 0).toNat = _
    rw [last]
    split
    · exact congrArg BitVec.toNat (TopTwins.flag_halves _).1
    · rfl
  · unfold read
    rw [r,r']
    change (extractWord32 (u.getMem (w b+24)) 1).toNat = _
    rw [last]
    split
    · rw [(TopTwins.flag_halves _).2]
      rfl
    · rfl
  · intro e he
    rw [getWord32_eq,getWord32_eq,older] <;> rw [alignToDword_toNat,small (by omega)] <;>
      unfold b <;> omega

#print axioms WriteAt.keep
#print axioms WriteAt.cache
#print axioms WriteAt.apart
#print axioms WriteAt.prior
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
