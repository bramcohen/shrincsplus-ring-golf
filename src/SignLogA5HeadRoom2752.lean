import SignLogA5RootScan2752
import SignLogOwnerTableStep2752
import SignLogOwnerScanTables2752

/-! Separate the bucket tables and links from high memory.
See SignLogA5HeadWrite2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (headPtr Inventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {d : Height} {c : ℕ → ℕ} {j : ℕ} {q : Word}

def HeadRoom (s : MachineState) : Prop :=
  ∀ j, j = 2 ∨ j = 3 → (headPtr s j).toNat + 512 ≤ 0x800000

theorem headRoom (a : SearchStart d s t) : HeadRoom t := by
  obtain ⟨_,ready,_⟩ := a.installed
  obtain ⟨w,nodes,prior,_⟩ := ready.allocated
  intro j hj
  have keep : headPtr t j = headPtr w j := by
    unfold headPtr TopSeek.word
    rw [prior _ (by rcases hj with rfl|rfl <;> decide)]
  rw [keep]
  rcases hj with rfl|rfl
  · have h : (headPtr w 2).toNat = 0x104000 + 0*(72*12250) + 32*12250 :=
      installedHead nodes 0 (by decide)
    rw [h]; decide
  · have h : (headPtr w 3).toNat = 0x104000 + 1*(72*12250) + 32*12250 :=
      installedHead nodes 1 (by decide)
    rw [h]; decide

theorem HeadRoom.scan (a : HeadRoom s) (f : OffCursor s t) : HeadRoom t := by
  intro j hj
  unfold headPtr
  rw [f.field (show j < 128 by omega) 8 (.inl rfl)]
  exact a j hj

def heapWrite (q : Word) : Prop := 0x104000 ≤ q.toNat ∧ q.toNat < 0x800000

theorem HeadRoom.link {k : Fin 128} {xs : List Word} (a : HeadRoom s)
    (inv : Inventory d s c) (child : j = 2 ∨ j = 3)
    (chain : Chain s (cells (headPtr s j) k) xs q)
    (used : ∀ x ∈ xs, PathWire.Occupied d c s x) : heapWrite q := by
  unfold heapWrite
  rcases chain_end chain with rfl|⟨x,hx,rfl⟩
  · have size : 1 < d.count := by cases d <;> decide
    have lo := (inv.cells j (by omega) (by omega)).head_range.1
    have hi := a j child
    rw [cells,cell,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨lo,hi,_⟩ := (used x hx).entry inv
    have off : (28 : Word).toNat = 28 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

def HeapOnly (s t : MachineState) : Prop :=
  ∀ x : Word, x.toNat < 0x104000 ∨ 0x800000 ≤ x.toNat → t.getMem x = s.getMem x

theorem HeapOnly.store {w : BitVec 32} (addr : heapWrite q)
    (mem : t.mem = (s.setWord32 q w).mem) : HeapOnly s t := by
  intro x hx
  have eq : t.getMem x = (s.setWord32 q w).getMem x := congrFun mem x
  rw [eq,WordMem.setWord32_eq]
  apply MachineState.getMem_setMem_ne
  rintro rfl
  unfold heapWrite at addr
  rw [alignToDword_toNat] at hx
  omega

theorem HeapOnly.stable (f : HeapOnly s t) : StableWords s t :=
  ⟨fun x hx => f x (by unfold LogCap.OwnerPass.ownerRegion at hx; omega),
    f _ (by decide),f _ (by decide),f _ (by decide)⟩

theorem HeadRoom.store (a : HeadRoom s) (f : HeapOnly s t) : HeadRoom t := by
  intro j hj
  have keep : headPtr t j = headPtr s j := by
    unfold headPtr TopSeek.word
    rw [f _ (by rcases hj with rfl|rfl <;> decide)]
  rw [keep]
  exact a j hj

#print axioms headRoom
#print axioms HeadRoom.scan
#print axioms HeadRoom.link
#print axioms HeapOnly.store
#print axioms HeapOnly.stable
#print axioms HeadRoom.store
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
