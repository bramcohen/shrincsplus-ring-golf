import SignLogCapChildCutFrame2752
import SignLogCapChildPending2752
import SignLogCapBankFreeze2752

/-! See docs/reduction/SignLogCapBankFreeze2752.md and the root cut in
docs/reduction/SignLogCapChildInsert2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open Alias29.U2752.LogHeads.Append (pointer Chain)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t : MachineState} {x d q : Word} {ws : List Word} {A : Word → Prop}
  {H i : Nat}

theorem terminalApart (chain : Chain s q ws d) (head : q ≠ x+28)
    (old : ∀ w ∈ ws, w ≠ x) : d ≠ x+28 := by
  induction chain with
  | nil => exact head
  | cons _ _ _ _ ih =>
    apply ih _ (fun w hw => old w (List.mem_cons_of_mem _ hw))
    exact fun e => old _ (List.mem_cons_self ..) (add_right_cancel e)

theorem alignedTail (e : Entry x) : (alignToDword (x+28)).toNat = x.toNat+24 := by
  unfold Entry at e
  have off : (28 : Word).toNat = 28 := rfl
  rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
  omega

theorem PairMemory.treeFrame (same : PairMemory s t)
    (prior : ∀ x, A x → Entry x ∧ (x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat)) : TreeFrame A s t := by
  have f := same.occupied prior
  refine ⟨?_,f.first,f.second,f.pair⟩
  have lo := same.valid.1
  have hi := same.valid.2.1
  intro z hz
  exact same.mem z (by omega) (by omega)

theorem PairMemory.tail (same : PairMemory s t) (valid : Entry x)
    (away : x.toNat+32 ≤ (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat+32 ≤ x.toNat) :
    pointer t (x+28) = pointer s (x+28) := by
  have lo := valid.1
  have pos := alignedTail valid
  unfold pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,same.mem _ (by omega) (by omega)]

theorem Layout.headGap (L : Layout H) (hi : 2 ≤ i) (cap : L.cap i = 12250)
    (k : Fin 128) (slot : L.occupiedSpace x) :
    (alignToDword (head (L.limit i) k)).toNat+8 ≤ x.toNat ∨
    x.toNat+32 ≤ (alignToDword (head (L.limit i) k)).toNat := by
  have room := L.limit_room hi cap
  rw [alignToDword_toNat,L.head_nat hi cap]
  obtain ⟨r,j,hr,hj,e⟩ := slot
  unfold Layout.slot at e
  rcases lt_trichotomy r i with lt | rfl | gt
  · have sep := L.ordered hr lt
    omega
  · omega
  · have sep := L.ordered hi gt
    omega

theorem PairMemory.headCell (same : PairMemory s t) (L : Layout H)
    (hi : 2 ≤ i) (cap : L.cap i = 12250) (k : Fin 128)
    (slot : L.occupiedSpace (TopHash.slot s)) :
    pointer t (head (L.limit i) k) = pointer s (head (L.limit i) k) ∧
      head (L.limit i) k ≠ TopHash.slot s+28 := by
  have gap := L.headGap hi cap k slot
  have low := (L.pool.link (L.head_link hi cap k)).1
  constructor
  · unfold pointer
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,same.mem _ (by omega) (by omega)]
  · intro e
    rw [e,alignedTail same.valid] at gap
    omega

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
