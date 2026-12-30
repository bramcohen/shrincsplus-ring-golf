import SignLogBootTransfer2752
import TopHashEntry

/-! The first three words survive the scan for twins. See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity)
open HT3.Frames (capacity)
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {j n : Nat} {base : Word}

theorem twinData (exit : TopTwins.Exit u v n base) (hi : j < 824)
    (x4 : u.getReg .x4 = frame j) (x8 : (u.getReg .x8).toNat = start j + 32*n)
    (x16 : (u.getReg .x16).toNat = start j) (bound : n < capacity j)
    (x : Word) (i : Nat) (le : i ≤ n) (pos : x.toNat = start j + 32*i)
    (k : Word) (small : k.toNat ≤ 16) :
    v.getMem (x+k) = u.getMem (x+k) := by
  have fj := frame_nat (j := j) (by omega)
  obtain ⟨low,high⟩ := allocation hi
  have addr : (x+k).toNat = x.toNat + k.toNat := BitVec.toNat_add_of_lt (by omega)
  obtain ⟨z,out,_,keep⟩ := exit.scan
  have ne : x+k ≠ u.getReg .x4 := by
    rw [x4]; intro e; rw [e,fj] at addr; omega
  rw [keep _ ne]
  rcases out with ⟨_,_,same⟩ | ⟨r,hr,_,_,_,mark⟩
  · exact same _
  · have left : x+k ≠ u.getReg .x8 + 24 := by
      intro e
      rw [e, BitVec.toNat_add, x8, show (24 : Word).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)] at addr
      omega
    have right : x+k ≠ TopTwins.slot u r + 24 := by
      intro e
      rw [e, TopTwins.slot, BitVec.toNat_add, BitVec.toNat_add, x16, BitVec.toNat_ofNat,
        show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (a := 32*r) (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at addr
      omega
    rw [mark,if_neg left,if_neg right]

theorem nonceBound (ptr : s.getReg .x4 = frame j) (tip : 412 ≤ j) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) : ((TopHash.nonce s).truncate 32).toNat < 5 := by
  have stop : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count]; rfl
  have first : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32]; rfl
  have val : (TopHash.nonce s).toNat = n := by
    change ((TopHash.slot s - TopHash.start s) >>> (5 : Nat)).toNat = n
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,first,stop]; omega),
      stop,first,Nat.shiftRight_eq_div_pow]
    omega
  rw [cap_tip tip] at room
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,val]
  omega

theorem Creation.fields (fresh : Creation j s u) (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 824)
    (ptr : s.getReg .x4 = frame j) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) :
    ∃ a l r m, TopHash.Saved s u a l r m ∧
      (412 ≤ j → (l.truncate 32).toNat < 5) ∧
      (j < 412 → ∀ b, b < 2 → InList s (2*j+b)
        (if b = 0 then (l.truncate 32).zeroExtend 64 else (r.truncate 32).zeroExtend 64)) := by
  cases fresh with
  | tip h saved => exact ⟨_,_,_,_,saved,fun _ => nonceBound ptr h room count,by intro bad; omega⟩
  | @pair a l r m hj left right saved =>
    have fits {k : Nat} {x : Word} (kl : 2 ≤ k) (hk : k < 824) (mem : InList s k x) : x.toNat < 2^32 := by
      obtain ⟨i,pos,limit⟩ := mem
      have bound := (inv.lists k kl hk).2.2
      unfold MEMORY_BYTES at bound
      omega
    refine ⟨a,l,r,m,saved,by intro bad; omega,?_⟩
    intro _ b hb
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · rw [if_pos rfl,ptr_truncate (fits (by omega) (by omega) left)]
      exact left
    · rw [if_neg (by decide),ptr_truncate (fits (by omega) (by omega) right)]
      exact right

theorem Inventory.created (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 824)
    (ptr : s.getReg .x4 = frame j) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n)
    (fresh : Creation j s u) (exit : TopTwins.Exit u v n base) :
    listEnd v j = start j + 32*(n+1) ∧
      ∀ i ≤ n, ∀ x : Word, x.toNat = start j + 32*i → Payload s v j x := by
  obtain ⟨a,l,r,m,⟨p,parsed,pslot,entry⟩,tip,pair⟩ := fresh.fields inv lo hi ptr room count
  have first := inv.pool.first lo hi
  have slotN : (TopHash.slot s).toNat = start j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← first,← count]; rfl
  have startN : (TopHash.start s).toNat = start j := by
    rw [TopHash.start,ptr,toNat_zext32,← first]; rfl
  have x4p : p.getReg .x4 = s.getReg .x4 := parsed.regs .x4 (by decide)
  have x4 : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans ptr
  have x8 : (u.getReg .x8).toNat = start j + 32*n := by rw [entry.out,pslot,slotN]
  have x16 : (u.getReg .x16).toNat = start j := by
    have sp : TopHash.start p = TopHash.start s := by
      rw [TopHash.start,TopHash.start,x4p,
        parsed.mem _ (.inr (by rw [ptr,frame_nat (by omega)]; omega))]
    rw [entry.scan,sp,startN]
  rw [walkCapacity lo] at room
  constructor
  · have endEq := exit.newEnd
    rw [x4,x8] at endEq
    unfold listEnd
    omega
  intro i le x pos
  obtain ⟨low,high⟩ := allocation hi
  have keep := twinData exit hi x4 x8 x16 room x i le pos
  rcases le.eq_or_lt with eq|lt
  · subst i
    have same : x = TopHash.slot p := BitVec.eq_of_toNat_eq (by rw [pos,pslot,slotN])
    have zero := keep 0 (by decide)
    rw [BitVec.add_zero] at zero
    unfold Payload
    rw [zero,keep 8 (by decide),keep 16 (by decide),same]
    refine ⟨?_,by rw [entry.left]; exact tip,?_⟩
    · rw [Signer.TopTokens.child,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_append,
        ← Nat.shiftLeft_add_eq_or_of_lt (u.getMem (TopHash.slot p)).isLt,Nat.shiftLeft_eq]
      have value := entry.value
      omega
    · intro hj b hb
      have source := pair hj b hb
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
      · rw [Signer.SaveTop.ptr,entry.left]
        exact source
      · rw [Signer.SaveTop.ptr,entry.right]
        exact source
  · apply inv.oldPayload lo hi (show InList s j x from ⟨i,by omega,by omega⟩)
    intro k hk
    have small : k.toNat ≤ 16 := by rcases hk with rfl|rfl|rfl <;> decide
    have addr : (x+k).toNat = x.toNat + k.toNat := BitVec.toNat_add_of_lt (by omega)
    rw [keep k small,entry.mem _ (.inl (by rw [pslot,slotN]; omega)),
      parsed.mem _ (.inr (by omega))]

#print axioms twinData
#print axioms nonceBound
#print axioms Creation.fields
#print axioms Inventory.created
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity)
open HT3.Frames (capacity)
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {j n : Nat} {base : Word}

theorem Inventory.put (inv : Inventory s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n)
    (store : Store s t u v n base) (fresh : Creation j t u) : Inventory v := by
  have pool := (inv.pool.store ptr lo hi room count store).1
  have h := inv.congr store.mem
  have countT : listEnd t j = listStart t j + 32*n := by
    simp only [listEnd,listStart,MachineState.getMem,store.mem]
    exact count
  obtain ⟨endEq,data⟩ := h.created lo hi (store.frame.trans ptr) room countT fresh store.exit
  have first := inv.pool.first lo hi
  have first' := pool.first lo hi
  have firstT := h.pool.first lo hi
  have slotN : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count]; rfl
  have startN : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32]; rfl
  obtain ⟨low,high⟩ := allocation hi
  have capEq := walkCapacity lo
  have keep := store_mem_at (r := s) ptr hi room store slotN startN (by omega) (by omega)
  have fj := frame_nat (j := j) (by omega)
  have eq (x : Word) : t.getMem x = s.getMem x := by simp only [MachineState.getMem,store.mem]
  have used : read v (node j+52) = read t (node j+52) := by
    rw [TopBatch.read_congr store.mem]
    apply read_of_word
    have pos := align_nat (n := node j+52) (by unfold node; omega)
    unfold node at pos
    apply keep
    · intro bad; rw [bad,fj] at pos; omega
    · unfold portArea; omega
    · unfold listArea; omega
  have grow : listEnd t j ≤ listEnd v j := by omega
  apply h.oneRow pool lo hi
  · intro q qlo f area
    rw [eq]
    apply keep
    · rintro rfl; unfold node at f; omega
    · unfold portArea; omega
    · unfold listArea; omega
  refine ⟨grow,by omega,?_,h.outputsKeep pool lo hi grow used ?_,?_⟩
  · rw [used,(pool j lo hi).2.2,← (h.pool j lo hi).2.2]
    exact h.used j lo hi
  · intro q qlo _
    rw [eq]
    apply keep
    · rintro rfl; omega
    · unfold portArea; omega
    · unfold listArea; omega
  · rintro x ⟨i,pos,lim⟩
    exact data i (by omega) x (by omega)

#print axioms Inventory.put
end Alias29.U2752.SignerLog.HT3Walk
