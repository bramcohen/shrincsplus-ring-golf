import SignLowerFrames
import WordMem

/-! Read the packed frame fields as 32-bit words. The first lazy
descent therefore needs no hypotheses on the heap before the call. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open WordMem

variable {s t u : MachineState} {j : Nat} {l : Layer}

private theorem read32 (h : Heap l (length l) s t) (lo : 1 ≤ j) (hi : j < count l)
    (n : Nat) (hn : n < 64) :
    t.getWord32 (addr j + w n) =
      extractWord32 (field l j (w (n/8*8)) (s.getMem (addr j + w (n/8*8)))) (n%8/4) := by
  have bound := count_le l
  have len := length_eq l
  have loc (k : Nat) (hk : k < 64) : (addr j + w k).toNat = base j + k := by
    rw [BitVec.toNat_add,addr_nat (by omega),bv_ofNat_toNat_of_lt (by omega)]
    unfold base
    omega
  have half : byteOffset (addr j + w n) = n%8 := by
    rw [byteOffset_eq,loc n hn]
    unfold base
    omega
  have al : alignToDword (addr j + w n) = addr j + w (n/8*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,loc n hn,loc _ (by omega)]
    unfold base
    omega
  rw [getWord32_eq, al, half, h.fieldAt _ lo (by omega) _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]

private theorem getLow (old x : Word) : extractWord32 (low old x) 0 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).1

private theorem getHigh (old x : Word) : extractWord32 (high old x) 1 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).2

private theorem lowHigh (old lo hi : Word) :
    extractWord32 (high (low old lo) hi) 0 = lo.truncate 32 :=
  (extractWord32_replaceWord32_other (low old lo) _).2.trans (getLow _ _)

private theorem highLow (old hi lo : Word) :
    extractWord32 (low (high old hi) lo) 1 = hi.truncate 32 :=
  (extractWord32_replaceWord32_other (high old hi) _).1.trans (getHigh _ _)

structure Fields (l : Layer) (j : Nat) (t : MachineState) : Prop where
  start : t.getWord32 (addr j + 0) = (lists l j).truncate 32
  finish : t.getWord32 (addr j + 4) = (lists l j).truncate 32
  limit : t.getWord32 (addr j + 8) = (LowerFrames.limit l j (lists l j)).truncate 32
  modulus : t.getWord32 (addr j + 12) = (w (LowerFrames.modulus l j)).truncate 32
  left : t.getWord32 (addr j + 16) = (if j < count l / 2 then ((w j <<< (7 : Nat)) + 0x92000) else 0).truncate 32
  parent : t.getWord32 (addr j + 20) = (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32
  step : t.getWord32 (addr j + 24) = 0
  cur : t.getWord32 (addr j + 28) = 0
  header : t.getMem (addr j + 32) = LowerFrames.header l j (origin l j) (level l j)
  triple : count l / 2 ≤ j → t.getWord32 (addr j + 40) = (72 * leaf l j (origin l j) + 0x80000).truncate 32
  out : t.getWord32 (addr j + 48) = (output l j (lists l j)).truncate 32
  used : t.getWord32 (addr j + 52) = (output l j (lists l j)).truncate 32
  stop : t.getWord32 (addr j + 56) = (LowerFrames.stop l j (lists l j)).truncate 32

theorem Heap.readback (h : Heap l (length l) s t) (j : Nat) (lo : 1 ≤ j) (hi : j < count l) :
    Fields l j t := by
  have rd := read32 h lo hi
  have len := length_eq l
  constructor
  · rw (config := { transparency := .default }) [rd 0 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 4 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 8 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 12 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 16 (by decide)]
    by_cases inner : j < count l / 2 <;> simp [field,word,links,w,getLow,inner]
  · rw (config := { transparency := .default }) [rd 20 (by decide)]
    by_cases inner : j < count l / 2 <;> simp [field,word,links,common,w,highLow,inner]
  · rw (config := { transparency := .default }) [rd 24 (by decide)]
    simp [field,word,links,common,w]
    rfl
  · rw (config := { transparency := .default }) [rd 28 (by decide)]
    simp [field,word,links,common,w]
    rfl
  · rw [h.fieldAt _ lo (by omega) _ (by decide)]
    rfl
  · intro tip
    rw (config := { transparency := .default }) [rd 40 (by decide)]
    simp [field,word,links,w,getLow,if_neg (Nat.not_lt.mpr tip)]
  · rw (config := { transparency := .default }) [rd 48 (by decide)]
    simp [field,word,links,common,w,lowHigh]
  · rw (config := { transparency := .default }) [rd 52 (by decide)]
    simp [field,word,links,common,w,getHigh]
  · rw (config := { transparency := .default }) [rd 56 (by decide)]
    simp [field,word,links,common,w,getLow]

theorem Heap.congr (h : Heap l j s t) (mem : u.mem = t.mem) : Heap l j s u := by
  constructor
  · intro p hp
    simpa only [MachineState.getMem,mem] using h.outside p hp
  · intro i lo hi off ho
    simpa only [MachineState.getMem,mem] using h.fieldAt i lo hi off ho

theorem Exit.descend (exit : Exit l s t) :
    ∃ u, Steps image t 13 13 u ∧ u.pc = seekPC l ∧ u.getReg .x4 = 0x92080 ∧
      TopSeek.Kept t u ∧ Heap l (length l) s u := by
  have f := exit.heap.readback 1 le_rfl (by cases l <;> decide)
  have left : t.getWord32 (0x92040 + 16) = 0x92080 := by
    have h := f.left
    rw [if_pos (by cases l <;> decide)] at h
    exact h
  obtain ⟨u,step,pc,frame,keep⟩ := (site l).initial_root exit.pc exit.root exit.start
    exit.batch left f.step f.cur
  exact ⟨u,step,pc,frame,keep,exit.heap.congr keep.mem⟩

end Alias29.U2752.LowerFrames
