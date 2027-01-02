import SignLogRetainedTopStore2752

/-! See SignLogRetainedTopArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

theorem TopArchive.put (old : TopArchive hash r s) (inv : Inventory s)
    (fixed : StaticCopy r s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (store : Store s t u v n b)
    (fresh : Creation j t u) (made : Made hash j t u) : TopArchive hash r v := by
  have before := inv.congr store.mem
  have after := inv.put ptr lo hi room count store fresh
  have current := old.read inv store.mem
  have copy := fixed.trans (.same store.mem)
  have frameT := store.frame.trans ptr
  have countT : listEnd t j = listStart t j + 32*n := by
    simp only [listEnd,listStart,MachineState.getMem,store.mem]
    exact count
  have fill := filling before frameT lo hi room countT store.saved store.exit
  have first := inv.pool.first lo hi
  have firstT := before.pool.first lo hi
  have firstV := after.pool.first lo hi
  have outside : OutsideRow t v j := by
    have keep := storeOutside inv ptr lo hi room count store
    have capEq := walkCapacity lo
    have fj := frame_nat (j := j) (by omega)
    have eq (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem,store.mem]
    intro q qlo f area
    rw [eq]
    apply keep
    · rintro rfl; unfold node at f; omega
    · left; unfold portArea; omega
    · unfold listArea; omega
  refine current.oneRow before hi outside ⟨fill.prior,?_⟩
  intro x mem
  obtain ⟨i,pos,limit⟩ := show InList v j x from mem
  have endEq := fill.limit
  by_cases earlier : i < n
  · exact .inl ⟨i,by omega,by omega⟩
  right
  have place : TopHash.slot t = x := BitVec.eq_of_toNat_eq (by have := fill.place; omega)
  subst x
  cases made with
  | tip tip fit modEq saved =>
    exact .tip tip copy frameT rfl fit modEq saved fill.current
  | pair inner fit modEq left right tags saved =>
    have leftHi := (InList.source (j := 2*j) before.lists (by omega) (by omega) left).hi
    have rightHi := (InList.source (j := 2*j+1) before.lists (by omega) (by omega) right).hi
    have small : MEMORY_BYTES < 2^32 := by decide
    exact .pair inner copy frameT rfl fit modEq tags (by omega) (by omega)
      (fill.current.record (pairRecord saved)) (childrenAt_of_outside after lo inner mem outside)

theorem BootEvents.archive (events : BootEvents hash r t) (initial : Inventory r)
    (first : TopArchive hash r r) : TopArchive hash r t := by
  induction events with
  | start => exact first
  | read prev mem ih => exact ih.read (prev.inventory installedBatchInsertion initial) mem
  | write prev ptr hi save ih =>
    exact ih.cursor (prev.inventory installedBatchInsertion initial) ptr hi save
  | put prev ptr lo hi room count store fresh made ih =>
    exact ih.put (prev.inventory installedBatchInsertion initial) (prev.staticCopy initial)
      ptr lo hi room count store fresh made
  | tip prev lo hi count input done ih =>
    exact ih.filter (prev.inventory installedBatchInsertion initial) lo hi count input done
  | batch prev lo hi site kids size maxR code pc input done actual ih =>
    exact ih.batch (prev.inventory installedBatchInsertion initial) (prev.staticCopy initial)
      lo hi site kids size maxR code pc input done actual

theorem WalkCopy.origin {seed : BitVec 128} {ra sp : Word} {d : MachineState}
    (copy : WalkCopy hash r t d) (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 2 ≤ j) (hi : j < 824) :
    TopOrigin hash r t j (Signer.SaveTop.source t j) :=
  copy.walk.1.archive (initialInventory a) (startArchive a) j lo hi _ (copy.source j lo hi)

#print axioms TopArchive.put
#print axioms BootEvents.archive
#print axioms WalkCopy.origin
end Alias29.U2752.SignerLog.HT3Walk
end
