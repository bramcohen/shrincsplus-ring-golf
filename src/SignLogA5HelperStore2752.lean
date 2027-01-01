import SignLogA5Opposite2752
import SignLogOwnerSavedPair2752

/-! Retaining paired live words through the shared terminal store.
See SignLogA5EndStep2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update endAt limitAt bump width)
open Stores.Owner.Lazy (record)
open PathWire (Occupied words)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {d : Height} {j : ℕ} {c : ℕ → ℕ}

theorem HeapOnly.update (f : HeapOnly s u) : Update s u 1 0 := by
  refine ⟨by decide,?_,?_,fun x lo hi _ _ => f x (.inl (by omega))⟩
  · rw [TopSeek.first,TopSeek.first,f _ (by decide)]
  · rw [endAt,endAt,TopSeek.word,TopSeek.word,f _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem HeapOnly.inventory (f : HeapOnly s u) (inv : Inventory d s c) :
    Inventory d u c := by
  have eq : bump c 1 0 = c := by funext i; simp [bump]
  have hi : 1 < 2*d.count := by have := width d; omega
  rw [← eq]
  exact inv.move f.update (by simpa using (inv.cells 1 le_rfl hi).size)

theorem HeapOnly.room (f : HeapOnly s u) (hj : j < 128) (room : endAt s j < limitAt s j) :
    endAt u j < limitAt u j := by
  have endEq := f.update.length hj
  have lim : limitAt u j = limitAt s j := congrArg BitVec.toNat (f.update.field hj 8 (by decide))
  simpa [endEq,lim] using room

def CommonWrite (s t u v : MachineState) : Prop :=
  ∀ q, t.getMem q = s.getMem q → v.getMem q = u.getMem q

theorem CommonWrite.store {q : Word} {w : BitVec 32}
    (l : u.mem = (s.setWord32 q w).mem) (r : v.mem = (t.setWord32 q w).mem) :
    CommonWrite s t u v := by
  intro x same
  have a : u.getMem x = (s.setWord32 q w).getMem x := congrFun l x
  have b : v.getMem x = (t.setWord32 q w).getMem x := congrFun r x
  rw [a,b,WordMem.setWord32_eq,WordMem.setWord32_eq]
  by_cases hit : x = alignToDword q
  · subst x
    rw [MachineState.getMem_setMem_eq,MachineState.getMem_setMem_eq,same]
  · rw [MachineState.getMem_setMem_ne hit,MachineState.getMem_setMem_ne hit,same]

theorem CommonWrite.label (f : CommonWrite s t u v) (x : Word) (same : words t x = words s x) :
    words v x = words u x := by
  obtain ⟨lo,hi⟩ := Prod.mk.inj same
  exact Prod.ext (f x lo) (f (x+8) hi)

theorem CommonWrite.frames (f : CommonWrite s t u v) (l : HeapOnly s u) (r : HeapOnly t v)
    (inv : PairedInventory d c s t) : PairedInventory d c u v := by
  have size := (width d).2
  have old (x : Word) (live : Occupied d c u x) : Occupied d c s x := by
    obtain ⟨i,m,lo,hi,lt,addr⟩ := live
    rw [record,l.update.first (show i < 128 by omega)] at addr
    exact ⟨i,m,lo,hi,lt,addr⟩
  refine ⟨l.inventory inv.left,r.inventory inv.right,?_,
    fun x hx => f.label x (inv.live.label x (old x hx)),
    fun x hx => f _ (inv.live.child x (old x hx))⟩
  intro i lo hi
  rw [r.update.first (show i < 128 by omega),l.update.first (show i < 128 by omega),
    inv.starts i lo hi]

#print axioms HeapOnly.update
#print axioms HeapOnly.inventory
#print axioms HeapOnly.room
#print axioms CommonWrite.store
#print axioms CommonWrite.label
#print axioms CommonWrite.frames
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
