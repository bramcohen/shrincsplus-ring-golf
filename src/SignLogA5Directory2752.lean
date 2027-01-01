import SignLogA5LinkCommit2752

/-! See SignLogA5Directory2752.md. -/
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

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

def Keyed (s : MachineState) (items : Fin 128 → List Word) :=
  ∀ i, ∀ x ∈ items i, Stores.Owner.LogRows.rootTag (s.getMem x) = i

def Directory (A c : ℕ → ℕ) (s t : MachineState) :=
  ∀ j, j = 2 ∨ j = 3 → ∃ items ends, Buckets s t (cells (headPtr s j)) items ends ∧
    (∀ i, ∀ x ∈ items i, At A c j x) ∧ Keyed s items

theorem initialDirectory (a : InitialPair h s t) (A : ℕ → ℕ) :
    Directory A (fun _ => 0) s t :=
  fun j hj => ⟨_,_,a.buckets j hj,by simp,by simp [Keyed]⟩

theorem At.index (a : At A c j x) (l : Layout h A c s) (child : j = 2 ∨ j = 3) :
    ∃ i < c j, x = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.record s j i := by
  obtain ⟨i,lt,eq⟩ := a
  have size : 3 < h.count := by cases h <;> decide
  exact ⟨i,lt,eq.trans (l.address (by omega) (by omega) lt.le).symm⟩

theorem At.levelZero (a : At A c j x) (child : j = 2 ∨ j = 3) : Level A c 0 x :=
  ⟨j,by omega,by omega,a⟩

theorem At.more (a : At A c j x) (le : c j ≤ e j) : At A e j x := by
  obtain ⟨i,lt,eq⟩ := a
  exact ⟨i,lt.trans_le le,eq⟩

theorem chainMove (chain : Chain s x xs q) (first : pointer u x = pointer s x)
    (next : ∀ y ∈ xs, pointer u (y+28) = pointer s (y+28)) : Chain u x xs q := by
  induction chain with
  | nil valid zero => exact .nil valid (first.trans zero)
  | @cons a x d ys valid rd node tail ih =>
    exact .cons valid (first.trans rd) node
      (ih (next x (by simp)) (fun y hy => next y (by simp [hy])))

structure Reads (A c : ℕ → ℕ) (j : ℕ) (base : Word) (s u : MachineState) : Prop where
  low : ∀ x, At A c j x → u.getMem x = s.getMem x
  cellsEq : ∀ i, pointer u (cells base i) = pointer s (cells base i)
  links : ∀ x, At A c j x → pointer u (x+28) = pointer s (x+28)

theorem moveTable (old : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x)
    (left : Reads A c j (headPtr s j) s u) (right : Reads A c j (headPtr s j) t v) :
    Buckets u v (cells (headPtr s j)) items ends :=
  ⟨fun i => chainMove (old.left i) (left.cellsEq i) (fun x hx => left.links x (live i x hx)),
    fun i => chainMove (old.right i) (right.cellsEq i) (fun x hx => right.links x (live i x hx)),
    old.apart⟩

theorem Directory.move (dir : Directory A c s t) (more : ∀ j, c j ≤ e j)
    (head : ∀ j, j = 2 ∨ j = 3 → headPtr u j = headPtr s j)
    (left : ∀ j, j = 2 ∨ j = 3 → Reads A c j (headPtr s j) s u)
    (right : ∀ j, j = 2 ∨ j = 3 → Reads A c j (headPtr s j) t v) :
    Directory A e u v := by
  intro j child
  obtain ⟨items,ends,table,live,keys⟩ := dir j child
  rw [head j child]
  exact ⟨items,ends,moveTable table live (left j child) (right j child),
    fun i x hx => (live i x hx).more (more j),fun i x hx => by
      rw [(left j child).low x (live i x hx)]
      exact keys i x hx⟩

theorem Reads.high (l : Layout h A c s) (child : j = 2 ∨ j = 3)
    (keep : ∀ z : Word, 0x104000 ≤ z.toNat → v.getMem z = t.getMem z) :
    Reads A c j (headPtr s j) t v := by
  have size : 3 < h.count := by cases h <;> decide
  have ptr (z : Word) (hz : 0x104000 ≤ z.toNat) : pointer v z = pointer t z := by
    rw [pointer,pointer,getWord32_eq,getWord32_eq,keep _ (by rw [alignToDword_toNat]; omega)]
  constructor
  · rintro _ ⟨i,lt,rfl⟩
    obtain ⟨_,min,_,max⟩ := l.span (j := j) (by omega) (by omega) lt
    apply keep
    rw [small (by omega)]
    exact min
  · intro i
    obtain ⟨low,high,_⟩ := (l.inv.cells j (by omega) (by omega)).head_range
    apply ptr
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · intro x hx
    have entry := (hx.occupied l (by omega) (by omega)).entry l.inv
    exact ptr _ (Stores.Owner.LogRows.record_link entry).1

theorem Directory.high (dir : Directory A c s t) (l : Layout h A c s)
    (head : ∀ j, j = 2 ∨ j = 3 → headPtr u j = headPtr s j)
    (left : ∀ z : Word, 0x104000 ≤ z.toNat → u.getMem z = s.getMem z)
    (right : ∀ z : Word, 0x104000 ≤ z.toNat → v.getMem z = t.getMem z) :
    Directory A c u v :=
  dir.move (fun _ => le_rfl) head (fun _ hj => .high l hj left) (fun _ hj => .high l hj right)

#print axioms initialDirectory
#print axioms At.index
#print axioms At.levelZero
#print axioms At.more
#print axioms chainMove
#print axioms moveTable
#print axioms Directory.move
#print axioms Reads.high
#print axioms Directory.high
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
