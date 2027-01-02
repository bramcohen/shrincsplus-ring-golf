import SignLogRetainedTopBatch2752

noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

structure Filling (s u v : MachineState) (j n : Nat) : Prop where
  limit : listEnd v j = start j+32*(n+1)
  place : (TopHash.slot s).toNat = start j+32*n
  current : SlotEq u v (TopHash.slot s)
  prior : ∀ x, InList s j x → SlotEq s v x

theorem afterTwin (exit : TopTwins.Exit u v n b) (hi : j < 824)
    (x4 : u.getReg .x4 = frame j) (x8 : (u.getReg .x8).toNat = start j + 32*n)
    (x16 : (u.getReg .x16).toNat = start j) (bound : n < capacity j)
    (le : k ≤ n) (pos : x.toNat = start j + 32*k) : SlotEq u v x := by
  have keep := twinData exit hi x4 x8 x16 bound x k le pos
  have zero := keep 0 (by decide)
  rw [BitVec.add_zero] at zero
  refine ⟨zero,keep 8 (by decide),keep 16 (by decide),lowTwin exit _ ?_⟩
  obtain ⟨low,high⟩ := allocation hi
  have off : (24 : Word).toNat = 24 := rfl
  rw [x4]
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add_of_lt (by omega),frame_nat (by omega)]
  omega

theorem filling (inv : Inventory s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n)
    (saved : ∃ a l r m, TopHash.Saved s u a l r m) (exit : TopTwins.Exit u v n b) :
    Filling s u v j n := by
  obtain ⟨a,l,r,m,p,parsed,pslot,entry⟩ := saved
  have first := inv.pool.first lo hi
  have slotN : (TopHash.slot s).toNat = start j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← first,← count] <;> rfl
  have startN : (TopHash.start s).toNat = start j := by
    rw [TopHash.start,ptr,toNat_zext32,← first] <;> rfl
  have x4p : p.getReg .x4 = s.getReg .x4 := parsed.regs .x4 (by decide)
  have x4 : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans ptr
  have x8 : (u.getReg .x8).toNat = start j + 32*n := by rw [entry.out,pslot,slotN]
  have x16 : (u.getReg .x16).toNat = start j := by
    have sp : TopHash.start p = TopHash.start s := by
      rw [TopHash.start,TopHash.start,x4p,
        parsed.mem _ (.inr (by rw [ptr,frame_nat (by omega)]; omega))]
    rw [entry.scan,sp,startN]
  rw [walkCapacity lo] at room
  refine ⟨?_,slotN,afterTwin exit hi x4 x8 x16 room le_rfl slotN,?_⟩
  · have endEq := exit.newEnd
    rw [x4,x8] at endEq
    unfold listEnd
    omega
  intro x mem
  obtain ⟨k,pos,limit⟩ := show InList s j x from mem
  have atK : x.toNat = start j+32*k := by omega
  refine SlotEq.trans ?_ (afterTwin exit hi x4 x8 x16 room (by omega) atK)
  obtain ⟨low,high⟩ := allocation hi
  have keep (d : Word) (le : d.toNat ≤ 24) : u.getMem (x+d) = s.getMem (x+d) := by
    have addr : (x+d).toNat = x.toNat+d.toNat := BitVec.toNat_add_of_lt (by omega)
    rw [entry.mem _ (.inl (by rw [pslot,slotN]; omega)),parsed.mem _ (.inr (by omega))]
  have zero := keep 0 (by decide)
  rw [BitVec.add_zero] at zero
  exact ⟨zero,keep 8 (by decide),keep 16 (by decide),by rw [keep 24 (by decide)]⟩

theorem pairRecord {a : BitVec 256}
    (saved : TopHash.Saved s u a (s.getReg .x17) (s.getReg .x18) m) :
    HT3.Matched.Record s u a m := by
  obtain ⟨p,_,pos,e⟩ := saved
  constructor <;> rw [← pos]
  · exact e.lo
  · exact e.hi
  · exact e.left
  · exact e.right
  · exact e.label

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

end Alias29.U2752.SignerLog.HT3Walk
end
