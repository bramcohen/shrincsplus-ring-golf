import SignLogCapChildReadback2752
import SignLogCapChildFilledDeep2752
import SignLogCapChildFilledTip2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
set_option maxHeartbeats 1800000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (mods)
open Heap (rowModulus)
open TopSeek (word)
variable {j i m : Nat} {h : Height} {s t : MachineState}

def parentMod (h : Height) (j : Nat) := rowModulus (moduli h) 1 (j/2)

private theorem rowMember (ms : List Nat) (i j : Nat) :
    rowModulus ms i j = 0 ∨ rowModulus ms i j ∈ ms := by
  induction ms generalizing i with
  | nil => exact .inl rfl
  | cons m ms ih =>
    rw [rowModulus]
    split
    · exact .inr (List.mem_cons_self ..)
    · exact (ih (2*i)).imp_right (List.mem_cons_of_mem _)

private theorem rowSmall (h : Height) (j : Nat) :
    rowModulus (moduli h) 1 j < 2^32 := by
  rcases rowMember (moduli h) 1 j with e|e
  · rw [e]; decide
  generalize rowModulus (moduli h) 1 j = m at *
  cases h <;> simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at e <;> omega

theorem Ready.modWord (a : Ready h s t) (lo : 1 ≤ j) (hi : j < h.count) :
    word t (framePtr j) 12 = divisor (rowModulus (moduli h) 1 j) := by
  have eq := (a.innerAt j lo hi).modulus
  have bound := rowSmall h j
  apply BitVec.eq_of_toNat_eq
  change ((rd t j 8#64 1).zeroExtend 64).toNat = _
  rw [eq,BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,atByte,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show rowModulus (moduli h) 1 j < 2^64 by omega),Nat.mod_eq_of_lt bound]

theorem Ready.modMember (a : Ready h s t) (lo : 2 ≤ j) (hi : j < 2*h.count) :
    parentMod h j ∈ mods h.value.toNat := by
  have low : 1 ≤ j/2 := by omega
  have high : j/2 < h.count := by omega
  obtain ⟨m,fit,eq⟩ := a.inventory.moduli _ low high
  rw [a.modWord low high] at eq
  have small := rowSmall h (j/2)
  have pos := fit.1
  have bound := fit.2.1
  have nat := congrArg BitVec.toNat eq
  rw [divisor,divisor,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
  have ms : moduli h = mods h.value.toNat ++ [0] := by cases h <;> rfl
  unfold parentMod
  rcases rowMember (moduli h) 1 (j/2) with e|e
  · omega
  have mem : rowModulus (moduli h) 1 (j/2) ∈ mods h.value.toNat ++ [0] := by rw [← ms]; exact e
  rw [List.mem_append,List.mem_singleton] at mem
  exact mem.resolve_right (by omega)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor)
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (mods Held joinHeader)
open Heap (rowModulus Placed)
open TopSeek (word)
structure Static (h : Height) (s : MachineState) : Prop where
  modEq : ∀ j, 1 ≤ j → j < h.count → word s (framePtr j) 12 = divisor (rowModulus (moduli h) 1 j)
  member : ∀ j, 2 ≤ j → j < 2*h.count → parentMod h j ∈ mods h.value.toNat
  header : ∀ d j : Nat, d < h.value.toNat → 2^d ≤ j → j < 2*2^d →
    s.getMem (framePtr j+32) = joinHeader h.value.toNat d j

variable {j i m : Nat} {h : Height} {s t u : MachineState} {c : Nat → Nat}

theorem Ready.staticData (a : Ready h s t) (pc : s.pc = h.entry)
    (run : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) : Static h t :=
  ⟨fun _ => a.modWord,fun _ => a.modMember,fun _ _ => Readback.headerAt pc run⟩

theorem Static.move (a : Static h s) (hi : j < 128)
    (keep : ∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x103000 →
      z ≠ framePtr j → z ≠ framePtr j+24 → t.getMem z = s.getMem z) : Static h t := by
  have eq (k : Nat) (hk : k < h.count) (off : Word) (ho : off.toNat = 8 ∨ off.toNat = 32) :
      t.getMem (framePtr k + off) = s.getMem (framePtr k + off) := by
    have size := (Heap.width h).2
    have dst := Lazy.frame_nat hi
    have src := Lazy.frame_nat (j := k) (by omega)
    have pos : (framePtr k+off).toNat = (framePtr k).toNat+off.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    apply keep _ (by omega) (by omega)
    · intro e
      rw [e] at pos
      omega
    · intro e
      have extra : (24 : Word).toNat = 24 := rfl
      rw [e,BitVec.toNat_add_of_lt (by omega)] at pos
      omega
  refine ⟨?_,a.member,?_⟩
  · intro k lo bound
    rw [← a.modEq k lo bound,word,word,eq k bound _ (by decide)]
  · intro d k depth first last
    have bound : k < h.count := by
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ h.value.toNat by omega)
      rw [pow_succ] at le
      unfold Height.count
      omega
    exact (eq k bound _ (.inr rfl)).trans (a.header d k depth first last)

theorem Static.table (a : Static h s) (v : Placed (childLayout h) h s c)
    (lo : 2 ≤ j) (hi : j < h.count) (ptr : s.getReg .x4 = framePtr j)
    (room : c j < (childLayout h).cap j) :
    HT3.Matched.Table s (c j) (parentMod h j) := by
  obtain ⟨m,tab⟩ := v.toInventory.table lo hi ptr (v.room lo (by omega) room)
  have cell := v.cells j (by omega) (by omega)
  have parent : TopHash.parent s = framePtr (j/2) := by
    rw [TopHash.parent,ptr]
    exact cell.parent
  have eq := tab.modEq
  rw [TopHash.modulus,parent] at eq
  have modEq := a.modEq (j/2) (by omega) (by omega)
  have same := congrArg BitVec.toNat (modEq.symm.trans eq)
  have bound := tab.fit.2.1
  have small : parentMod h j < 2^32 := by
    have member := a.member j lo (by omega)
    generalize parentMod h j = n at *
    cases h <;> simp only [Height.value,show (4 : Word).toNat = 4 from rfl,
      show (5 : Word).toNat = 5 from rfl,show (6 : Word).toNat = 6 from rfl,
      mods,List.mem_cons,List.not_mem_nil,or_false] at member <;> omega
  unfold parentMod at small
  rw [divisor,divisor,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  rw [parentMod,same]
  exact tab

theorem pairFromHeld {P : Word → Prop} (lo : 2 ≤ j) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (root : s.getReg .x6 = 0x101040)
    (ready : ChildReady s) (left : Held P s i (s.getReg .x17))
    (right : Held P s i (s.getReg .x18)) : TopHash.PairReady s := by
  have span (p : Word) (e : OwnerOffer.Entry p) : TopHash.Span p 16 := by
    unfold OwnerOffer.Entry at e
    constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  refine ⟨⟨ready.hash,ready.src,ready.len,ready.dst,ready.radix⟩,?_,?_,
    span _ left.1.basic.1,span _ right.1.basic.1⟩
  · rw [ptr,root]
    exact Lazy.frame_ne lo hi
  · rw [ptr]
    exact ⟨by rw [Lazy.frame_nat hi]; omega,(Lazy.frame_span hi).2,(Lazy.frame_span hi).1⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
def remaining (h : Height) (j : Nat) := h.value.toNat - j.log2

structure Frames (h : Height) (s : MachineState) (c : Nat → Nat)
    (v : Nat → Nat → RowLabel) : Prop where
  placed : Placed (childLayout h) h s c
  fields : Static h s
  filled : (childLayout h).Filled c (remaining h) (parentMod h) v s

variable {h : Height} {s t : MachineState} {j : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {p : Word}

theorem Ready.frames (a : Ready h s t) (pc : s.pc = h.entry)
    (run : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) :
    Frames h t (fun _ => 0) v :=
  ⟨a.placed,a.staticData pc run,fun _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem Frames.cursor (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Frames h t c v := by
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  refine ⟨a.placed.cursor lo hi mem,a.fields.move small (fun z _ _ _ ne => mem z ne),
    a.filled.fixed ?_⟩
  intro z hz
  apply mem
  intro eq
  have addr := Lazy.frame_nat small
  have off : (24 : Word).toNat = 24 := rfl
  unfold Alias29.U2752.LogHeads.Bucket.Site.fixedAddr at hz
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
  omega

theorem Frames.append (a : Frames h s c v) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (room : c j < (childLayout h).cap j) (ptr : s.getReg .x4 = framePtr j)
    (valid : OwnerOffer.Entry p) (write : ExtensionMemory s t p)
    (start : TopSeek.first t (framePtr j) = TopSeek.first s (framePtr j))
    (last : endAt t j = endAt s j + 32)
    (next : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t) :
    Frames h t (bump c j) v := by
  have size := (Heap.width h).2
  refine ⟨a.placed.appendSlot lo hi room ptr valid write start last,
    a.fields.move (j := j) (by omega) ?_,next⟩
  intro z low high ne _
  exact write.frames valid _ (by omega) (by omega) (by rw [ptr]; exact ne)
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
