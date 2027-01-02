import SignLogRetainedTopBatch2752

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

#print axioms afterTwin
#print axioms filling
#print axioms pairRecord
end Alias29.U2752.SignerLog.HT3Walk
end
