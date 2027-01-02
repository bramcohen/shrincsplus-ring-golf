import TopSeekDescend
import SignLogHT3WalkRecords2752
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import SignLogHT3WalkTip2752
namespace Alias29.U2752.SignerLog.HT3Walk
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span Kept)

variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {i : Word}

theorem frame_nat (hj : j < 2^40) : (frame j).toNat = 0x92000 + 64*j := by
  unfold frame; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem offset_nat (i : Word) : (TopSeek.offset i).toNat = 64 * (i.toNat % 2) := by
  unfold TopSeek.offset TopSeek.side
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and]
  have one : (1 : Word).toNat = 1 := rfl
  rw [one, Nat.and_one_is_mod, Nat.shiftLeft_eq]
  have : i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem child_frame (hj : j < 2^30) (i : Word) :
    frame (2*j) + TopSeek.offset i = frame (2*j + i.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  have two : i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_add, offset_nat, frame_nat (by omega), frame_nat (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem descend_join (c : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (mode : s.getReg .x7 = 0)
    (hj : j < 2^30) (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) (step : word s (frame j) 24 = i)
    (cursor : word s (frame j) 28 = 0) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = b ∧ t.getReg .x4 = frame (2*j + i.toNat % 2) ∧ Kept s t := by
  have ne : frame (2*j) ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this; simp at this
  obtain ⟨t, run, tpc, x4, keep⟩ :=
    TopSeek.descend_child c pc ptr nr mode span space left ne step cursor
  exact ⟨t, run, tpc, x4.trans (child_frame hj i), keep⟩

theorem descend_root (c : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame 1) (ref : s.getReg .x6 = frame 1) (mode : s.getReg .x7 = 0)
    (span : Span (frame 1) 64)
    (left : word s (frame 1) 16 = frame 2) (step : word s (frame 1) 24 = i)
    (cursor : word s (frame 1) 28 = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = b ∧ t.getReg .x4 = frame (2 + i.toNat % 2) ∧ Kept s t := by
  have rootTest : TopSeek.root s = true := by rw [TopSeek.root, ptr, ref]; simp
  obtain ⟨u, visit, here, frm, keep⟩ := TopSeek.seek c pc (ptr.symm ▸ span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootTest, if_true] at visit here
  have same (k : Nat) : TopSeek.field u k = word s (frame 1) k := by
    rw [TopSeek.field, frm, ptr, word, word, MachineState.getMem, MachineState.getMem, keep.mem]
  obtain ⟨t, run, next, out⟩ := TopSeek.join c here (by rw [frm, ptr]; exact span)
  have empty : TopSeek.live u = false := by rw [TopSeek.live, same, cursor]; rfl
  have lazy : TopSeek.batch u = false := by rw [TopSeek.batch, keep.regs _ (by decide), mode]; rfl
  have target := out.frame
  simp only [TopSeek.joinCost, TopSeek.joinPC, empty, lazy, Bool.false_eq_true, Bool.false_or,
    if_false] at run next target
  rw [TopSeek.draw, same, same, left, step] at target
  rw [TopSeek.loc, Nat.mul_zero, BitVec.add_zero] at next
  exact ⟨t, visit.trans run, next, target.trans (child_frame (j := 1) (by decide) i),
    keep.trans out.toKept⟩
end
section
section
def cap (j : Nat) : Nat :=
  if j < 2 then 1 else if j < 4 then 7183 else if j < 8 then 1492 else if j < 16 then 543
  else if j < 32 then 263 else if j < 64 then 180 else if j < 128 then 144
  else if j < 206 then 140 else if j < 256 then 14 else if j < 412 then 13 else 5

def stepCap (j : Nat) : Nat := 2 * cap (2 * j) + 1

def recCost (n : Nat) : Nat := 7 * n + 435
def stepCost (x : Nat) : Nat := 4 * (x / 2 + 1) + 40

def recSum (N : Nat) : Nat := 7 * (N * (N - 1) / 2) + 435 * N

def stepSum (M : Nat) : Nat := 4 * ((M / 2) * (M / 2 - 1) + (M % 2) * (M / 2)) + 44 * M

theorem half_succ (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ m =>
    have e : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [e, Nat.add_mul_div_left _ _ (by decide)]
    simp

theorem recSum_succ (n : Nat) : recSum (n + 1) = recSum n + recCost n := by
  unfold recSum recCost
  rw [Nat.add_sub_cancel, half_succ]
  ring

theorem stepSum_succ (x : Nat) : stepSum (x + 1) = stepSum x + stepCost x := by
  unfold stepSum stepCost
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have a : (2 * k + 1) / 2 = k := by omega
    have b : (2 * k + 1) % 2 = 1 := by omega
    have c : 2 * k / 2 = k := by omega
    have d : 2 * k % 2 = 0 := by omega
    rw [a, b, c, d]
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  · have a : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have b : (2 * k + 1 + 1) % 2 = 0 := by omega
    have c : (2 * k + 1) / 2 = k := by omega
    have d : (2 * k + 1) % 2 = 1 := by omega
    rw [a, b, c, d]
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring

theorem recSum_mono {a b : Nat} (h : a ≤ b) : recSum a ≤ recSum b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [recSum_succ]; omega

theorem stepSum_mono {a b : Nat} (h : a ≤ b) : stepSum a ≤ stepSum b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [stepSum_succ]; omega

def recLeft (N c : Nat) : Nat := recSum N - recSum c
def stepLeft (M x : Nat) : Nat := stepSum M - stepSum x

def nodes : Finset Nat := Finset.Ico 2 824
def joins : Finset Nat := Finset.Ico 1 412

def phi (c st : Nat → Nat) : Nat :=
  (∑ j ∈ nodes, recLeft (cap j) (c j)) + ∑ j ∈ joins, stepLeft (stepCap j) (st j)

theorem sum_update (s : Finset Nat) (f : Nat → Nat → Nat) (c : Nat → Nat) {j : Nat} (hj : j ∈ s)
    (v : Nat) :
    (∑ i ∈ s, f i (Function.update c j v i)) + f j (c j) = (∑ i ∈ s, f i (c i)) + f j v := by
  rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => f i (c i)) hj]
  have rest : ∑ i ∈ s.erase j, f i (Function.update c j v i) = ∑ i ∈ s.erase j, f i (c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, rest]
  omega

theorem phi_record (c st : Nat → Nat) {j : Nat} (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j) :
    phi (Function.update c j (c j + 1)) st + recCost (c j) = phi c st := by
  have mem : j ∈ nodes := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update nodes (fun i x => recLeft (cap i) x) c mem (c j + 1)
  have mono := recSum_mono (Nat.succ_le_of_lt room)
  have split : recLeft (cap j) (c j) = recLeft (cap j) (c j + 1) + recCost (c j) := by
    unfold recLeft
    rw [recSum_succ] at mono ⊢
    omega
  unfold phi
  omega

theorem phi_step (c st : Nat → Nat) {j : Nat} (lo : 1 ≤ j) (hi : j < 412)
    (room : st j < stepCap j) :
    phi c (Function.update st j (st j + 1)) + stepCost (st j) = phi c st := by
  have mem : j ∈ joins := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update joins (fun i x => stepLeft (stepCap i) x) st mem (st j + 1)
  have mono := stepSum_mono (Nat.succ_le_of_lt room)
  have split : stepLeft (stepCap j) (st j) = stepLeft (stepCap j) (st j + 1) + stepCost (st j) := by
    unfold stepLeft
    rw [stepSum_succ] at mono ⊢
    omega
  unfold phi
  omega

def phi0 : Nat := (∑ j ∈ nodes, recSum (cap j)) + ∑ j ∈ joins, stepSum (stepCap j)

theorem phi_le (c st : Nat → Nat) : phi c st ≤ phi0 := by
  unfold phi phi0
  exact Nat.add_le_add
    (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)
    (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)

theorem phi0_eq : phi0 = 685593058 := by decide +kernel
end
section
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
variable {r s : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word} {j f : Nat}

def lo32 (s : MachineState) (q : Word) : Word := (extractWord32 (s.getMem q) 0).zeroExtend 64
def hi32 (s : MachineState) (q : Word) : Word := (extractWord32 (s.getMem q) 1).zeroExtend 64

theorem word_lo (s : MachineState) (p : Word) (k : Nat)
    (hd : alignToDword (BitVec.ofNat 64 k) = BitVec.ofNat 64 k)
    (hb : byteOffset (BitVec.ofNat 64 k) / 4 = 0) :
    TopSeek.word s p k = lo32 s (p + BitVec.ofNat 64 k) := by
  unfold TopSeek.word lo32; rw [hd, hb]

theorem word_hi (s : MachineState) (p : Word) (k d : Nat)
    (hd : alignToDword (BitVec.ofNat 64 k) = BitVec.ofNat 64 d)
    (hb : byteOffset (BitVec.ofNat 64 k) / 4 = 1) :
    TopSeek.word s p k = hi32 s (p + BitVec.ofNat 64 d) := by
  unfold TopSeek.word hi32; rw [hd, hb]

def portArea (q : Word) : Prop := 0x2000 ≤ q.toNat ∧ q.toNat < 0x2060

def listArea (r : MachineState) (j : Nat) (q : Word) : Prop :=
  listStart r j ≤ q.toNat ∧ q.toNat < listStart r j + 32 * cap j

def Written (r : MachineState) (q : Word) : Prop :=
  portArea q ∨ (∃ j, 1 ≤ j ∧ j < 824 ∧ (q = frame j ∨ q = frame j + 24)) ∨
    ∃ j, 2 ≤ j ∧ j < 824 ∧ listArea r j q

structure Shape (r : MachineState) (M : Nat → Nat) : Prop where
  listLo : ∀ j, 2 ≤ j → j < 824 → 0x9ee00 ≤ listStart r j
  listAlign : ∀ j, 2 ≤ j → j < 824 → listStart r j % 8 = 0
  listTop : ∀ j, 2 ≤ j → j < 824 → listStart r j + 32 * cap j ≤ 0xff6000
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart r j + 32 * cap j ≤ listStart r k
  limit : ∀ j, 2 ≤ j → j < 824 → (lo32 r (frame j + 8)).toNat = listStart r j + 32 * cap j
  left : ∀ j, 1 ≤ j → j < 824 → lo32 r (frame j + 16) = if j < 412 then frame (2*j) else 0
  parent : ∀ j, 2 ≤ j → j < 824 → hi32 r (frame j + 16) = frame (j/2)
  modulus : ∀ j, 1 ≤ j → j < 412 → Fits (M j) ∧ hi32 r (frame j + 8) = divisor (M j)
  nodes : ∀ j, 412 ≤ j → j < 824 → TopHash.Span (lo32 r (frame j + 40)) 72

structure Heap (r s : MachineState) (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  start : ∀ j, 1 ≤ j → j < 824 → listStart s j = listStart r j
  finish : ∀ j, 2 ≤ j → j < 824 → listEnd s j = listStart r j + 32 * c j
  bound : ∀ j, 2 ≤ j → j < 824 → c j ≤ cap j
  step : ∀ j, 1 ≤ j → j < 412 → TopSeek.word s (frame j) 24 = BitVec.ofNat 64 (st j)
  cursor : ∀ j, 1 ≤ j → j < 412 → TopSeek.word s (frame j) 28 = cur j
  outside : ∀ q, ¬ Written r q → s.getMem q = r.getMem q

structure HeapUpTo (f : Nat) (r s : MachineState) (c st : Nat → Nat) (cur : Nat → Word) :
    Prop where
  start : ∀ j, 1 ≤ j → j < 824 → listStart s j = listStart r j
  finish : ∀ j, 2 ≤ j → j ≤ f → j < 824 → listEnd s j = listStart r j + 32 * c j
  bound : ∀ j, 2 ≤ j → j ≤ f → j < 824 → c j ≤ cap j
  step : ∀ j, 1 ≤ j → j ≤ f → j < 412 → TopSeek.word s (frame j) 24 = BitVec.ofNat 64 (st j)
  cursor : ∀ j, 1 ≤ j → j ≤ f → j < 412 → TopSeek.word s (frame j) 28 = cur j
  outside : ∀ q, ¬ Written r q → s.getMem q = r.getMem q

theorem Heap.toUpTo (h : Heap r s c st cur) : HeapUpTo 823 r s c st cur :=
  ⟨h.1, fun j a _ b => h.2 j a b, fun j a _ b => h.3 j a b,
    fun j a _ b => h.4 j a b, fun j a _ b => h.5 j a b, h.6⟩

theorem HeapUpTo.toHeap (h : HeapUpTo 823 r s c st cur) : Heap r s c st cur :=
  ⟨h.1, fun j a b => h.2 j a (by omega) b, fun j a b => h.3 j a (by omega) b,
    fun j a b => h.4 j a (by omega) b, fun j a b => h.5 j a (by omega) b, h.6⟩

theorem frame_lt (hj : j < 824) : (frame j).toNat < 0x9ee00 := by
  rw [frame_nat (by omega)]; omega

theorem frame_add_nat (hj : j < 824) (d : Nat) (hd : d < 64) :
    (frame j + BitVec.ofNat 64 d).toNat = 0x92000 + 64*j + d := by
  rw [BitVec.toNat_add, frame_nat (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega),
    Nat.mod_eq_of_lt (show 0x92000 + 64*j + d < 2^64 by omega)]

theorem static_unwritten (shape : Shape r M) (lo : 1 ≤ j) (hj : j < 824) (d : Nat)
    (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    ¬ Written r (frame j + BitVec.ofNat 64 d) := by
  have e := frame_add_nat hj d hd
  rintro (port | ⟨k, k1, k2, eq | eq⟩ | ⟨k, k1, k2, a, b⟩)
  · unfold portArea at port; omega
  · have := congrArg BitVec.toNat eq; rw [e, frame_nat (by omega)] at this; omega
  · have := congrArg BitVec.toNat eq
    rw [e, BitVec.toNat_add, frame_nat (by omega)] at this
    simp at this; omega
  · have := shape.listLo k k1 k2; omega

theorem HeapUpTo.static (heap : HeapUpTo f r s c st cur) (shape : Shape r M) (lo : 1 ≤ j)
    (hj : j < 824) (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    s.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
  heap.outside _ (static_unwritten shape lo hj d hd h8 h0 h24)

theorem Heap.static (heap : Heap r s c st cur) (shape : Shape r M) (lo : 1 ≤ j) (hj : j < 824)
    (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    s.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
  heap.toUpTo.static shape lo hj d hd h8 h0 h24

theorem toNat_zext32 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]

theorem Heap.tip_inputs (heap : Heap r s c st cur) (shape : Shape r M)
    (ports : TopHash.Ports s) (ptr : s.getReg .x4 = frame j) (lo : 412 ≤ j) (hj : j < 824)
    (room : c j < cap j) :
    TopSeek.Span (s.getReg .x4) 64 ∧
    (TopSeek.word s (s.getReg .x4) 4).ult (TopSeek.word s (s.getReg .x4) 8) = true ∧
    TopSeek.word s (s.getReg .x4) 16 = 0 ∧
    TopHash.TipReady s ∧ TopHash.Space s ∧ Fits (M (j/2)) ∧
    TopHash.modulus s = divisor (M (j/2)) ∧
    (TopHash.start s).toNat % 8 = 0 ∧
    (TopHash.start s).toNat + 32 * c j = (TopHash.slot s).toNat ∧
    (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES ∧
    (s.getReg .x4).toNat % 8 = 0 ∧
    (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat := by
  have fj := frame_nat (j := j) (by omega)
  have st0 := heap.start j (by omega) hj
  have en := heap.finish j (by omega) hj
  have llo := shape.listLo j (by omega) hj
  have lal := shape.listAlign j (by omega) hj
  have ltop := shape.listTop j (by omega) hj
  have startN : (TopHash.start s).toNat = listStart r j := by
    rw [TopHash.start, ptr, toNat_zext32, ← st0]; rfl
  have slotN : (TopHash.slot s).toNat = listStart r j + 32 * c j := by
    rw [TopHash.slot, ptr, toNat_zext32, ← en]; rfl
  have g (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :=
    heap.static shape (j := j) (by omega) hj d hd h8 h0 h24
  have limitN : (TopSeek.word s (frame j) 8).toNat = listStart r j + 32 * cap j := by
    rw [word_lo s _ 8 rfl rfl, lo32, g 8 (by decide) (by decide) (by decide) (by decide)]
    exact shape.limit j (by omega) hj
  have endN : (TopSeek.word s (frame j) 4).toNat = listStart r j + 32 * c j := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32, ← en]
    rfl
  have span : TopSeek.Span (frame j) 64 := by
    unfold TopSeek.Span; rw [fj]; unfold MEMORY_BYTES; omega
  have hspan : TopHash.Span (frame j) 64 := ⟨by rw [fj]; omega, by rw [fj]; unfold MEMORY_BYTES; omega,
    by rw [fj]; omega⟩
  have parentEq : TopHash.parent s = frame (j/2) := by
    rw [TopHash.parent, ptr]
    have e := g 16 (by decide) (by decide) (by decide) (by decide)
    have p := shape.parent j (by omega) hj
    rw [hi32] at p
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, e]; exact p
  have pf := frame_nat (j := j/2) (by omega)
  have pspan : TopHash.Span (frame (j/2)) 64 := ⟨by rw [pf]; omega,
    by rw [pf]; unfold MEMORY_BYTES; omega, by rw [pf]; omega⟩
  obtain ⟨fit, md⟩ := shape.modulus (j/2) (by omega) (by omega)
  have modEq : TopHash.modulus s = divisor (M (j/2)) := by
    rw [TopHash.modulus, parentEq]
    have e := heap.static shape (j := j/2) (by omega) (by omega) 8 (by decide) (by decide)
      (by decide) (by decide)
    rw [hi32] at md
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, e]; exact md
  have tripleEq : TopHash.triple s = lo32 r (frame j + 40) := by
    rw [TopHash.triple, ptr, lo32]
    rw [show (40 : Word) = BitVec.ofNat 64 40 from rfl,
      g 40 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨by rw [ptr]; exact span, ?_, ?_, ⟨ports, by rw [ptr]; exact hspan, ?_⟩,
    ⟨by rw [ptr]; exact hspan, by rw [parentEq]; exact pspan, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
    fit, modEq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptr]; simp only [BitVec.ult, decide_eq_true_eq]; rw [endN, limitN]; omega
  · rw [ptr, word_lo s _ 16 rfl rfl, lo32, g 16 (by decide) (by decide) (by decide) (by decide)]
    have l := shape.left j (by omega) hj
    rw [lo32, if_neg (by omega)] at l
    exact l
  · rw [tripleEq]; exact shape.nodes j lo hj
  · rw [slotN]; omega
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [slotN]; omega
  · rw [ptr, slotN, fj]; omega
  · rw [parentEq, slotN, pf]; omega
  · rw [startN]; omega
  · rw [startN, slotN]
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [ptr, fj]; omega
  · rw [ptr, startN, fj]; omega
end
end
end Alias29.U2752.SignerLog.HT3Walk
