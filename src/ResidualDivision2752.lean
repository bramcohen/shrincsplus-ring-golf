import Alias29StartBase
import Uniform2752UnrankSplit

/-!
# Two-word residual rank divided by a one-word count

A relocatable RV64 block for the division after selecting a product bucket.
The high word starts below the divisor, so the quotient fits in one word.
Each iteration consumes a bit from the low word and inserts a quotient bit
in its place. The only branch tests the loop counter.

This implementation is a witness. Its placement and use by the verifier
remain to be checked against the actual image.
-/

namespace Alias29.U2752.RankDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 4000

/-- One step of binary long division with the unprocessed bits above the
partial quotient in `lo`. -/
private def advance (lo hi d : Word) : Word × Word :=
  let r := hi + hi + (lo >>> 63)
  if r < d then (lo + lo, r) else (lo + lo + 1, r - d)

/-- There are `k` bits left. The processed prefix has quotient `q` and
remainder `hi` when divided by `d`. -/
private def Packed (z : Nat) (d : Word) (k : Nat) (lo hi : Word) : Prop :=
  ∃ q tail : Nat, q < 2^(64-k) ∧ tail < 2^k ∧ hi.toNat < d.toNat ∧
    lo.toNat = tail * 2^(64-k) + q ∧
    z = (hi.toNat + d.toNat*q) * 2^k + tail

/-- Doubling the packed word discards exactly the next bit. -/
private theorem unpack {lo : Word} {k q tail : Nat} (bits : k < 64)
    (size : q < 2^(64-(k+1))) (short : tail < 2^(k+1))
    (pack : lo.toNat = tail * 2^(64-(k+1)) + q) :
    ∃ u : Nat, u < 2^k ∧ (lo >>> 63).toNat < 2 ∧
      tail = (lo >>> 63).toNat * 2^k + u ∧
      (lo+lo).toNat = u * 2^(64-k) + 2*q ∧ (lo+lo).toNat + 1 < 2^64 := by
  let b := tail / 2^k
  let u := tail % 2^k
  let scale := 2^(64-(k+1))
  have pos : 0 < 2^k := Nat.two_pow_pos _
  have split : tail = b * 2^k + u := by
    rw [Nat.mul_comm b]
    exact (Nat.div_add_mod _ _).symm
  have small : b < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.pow_succ] at short; omega)
  have fits : u < 2^k := Nat.mod_lt _ pos
  have total : 2^k * scale = 2^63 := by
    unfold scale
    rw [← Nat.pow_add, show k + (64-(k+1)) = 63 by omega]
  have under : u * scale + q < 2^63 := calc
    _ < (u+1) * scale := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left size _
    _ ≤ 2^k * scale := Nat.mul_le_mul_right _ fits
    _ = _ := total
  have layout : lo.toNat = b * 2^63 + (u * scale + q) := by
    change lo.toNat = tail * scale + q at pack
    rw [pack, split, Nat.add_mul, Nat.mul_assoc, total, Nat.add_assoc]
  have next : (lo >>> 63).toNat = b := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have twice : (lo+lo).toNat = 2 * (u * scale + q) := by
    rw [BitVec.toNat_add]
    omega
  have width : 2^(64-k) = 2 * scale := by
    rw [show 64-k = 64-(k+1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [next, twice, width]
  exact ⟨u, fits, small, split, by ring, by omega⟩

private theorem Packed.step {z k : Nat} {d lo hi : Word}
    (inv : Packed z d (k+1) lo hi) (bits : k < 64) (small : d.toNat ≤ 2^63) :
    Packed z d k (advance lo hi d).1 (advance lo hi d).2 := by
  obtain ⟨q, tail, size, short, top, pack, value⟩ := inv
  obtain ⟨u, fits, bit, split, twice, plus⟩ := unpack bits size short pack
  let r := hi + hi + (lo >>> 63)
  have exactR : r.toNat = 2*hi.toNat + (lo >>> 63).toNat := by
    unfold r
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  have width : 2^(64-k) = 2 * 2^(64-(k+1)) := by
    rw [show 64-k = 64-(k+1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
  have value' : z = (r.toNat + d.toNat * (2*q)) * 2^k + u := by
    rw [value, Nat.pow_succ, split, exactR]
    ring
  unfold advance
  dsimp only
  by_cases h : r < d
  · rw [if_pos h]
    exact ⟨2*q, u, by rw [width]; omega, fits, BitVec.lt_def.mp h, twice, value'⟩
  · rw [if_neg h]
    have large : d.toNat ≤ r.toNat := Nat.le_of_not_gt (mt BitVec.lt_def.mpr h)
    have sub := BitVec.toNat_sub_of_le (BitVec.le_def.mpr large)
    refine ⟨2*q+1, u, by rw [width]; omega, fits, ?_, ?_, ?_⟩
    · change (r-d).toNat < d.toNat
      omega
    · change (lo+lo+1).toNat = _
      rw [BitVec.toNat_add, show (1:Word).toNat = 1 by rfl, Nat.mod_eq_of_lt plus, twice,
        Nat.add_assoc]
    · have carry : (r-d).toNat + d.toNat*(2*q+1) = r.toNat + d.toNat*(2*q) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      change z = ((r-d).toNat + d.toNat*(2*q+1)) * 2^k + u
      rwa [carry]

/-- Bring down the next bit with SRLI and two ADDs. SLTU followed by ADDI
makes a mask of zero if the remainder is small and all ones otherwise.
AND and SUB conditionally subtract the divisor. ADD and SUB append the
quotient bit by subtracting the mask. The last ADDI decrements x17. -/
def body : List (BitVec 32) := [
  0x03f55793, 0x00b585b3, 0x00f585b3,
  0x00c5b7b3, 0xfff78793, 0x00c7f833, 0x410585b3,
  0x00a50533, 0x40f50533, 0xfff88893]

/-- ADDI x17, x0, 64 before the loop and BNE x17, x0, -40 after the body. -/
def code : List (BitVec 32) := [0x04000893] ++ body ++ [0xfc089ce3]

def clobber : List Reg := [.x10, .x11, .x15, .x16, .x17]

abbrev bodyRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x11) (.reg .x11))
  let e1 : E := (.bin .srl (.reg .x10) (.c 63#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 (.reg .x12))
  let e4 : E := (.bin .add e3 (.c 0xffffffffffffffff#64))
  let e5 : E := (.bin .and e4 (.reg .x12))
  ⟨⟨{ RegFile.init with r10 := (.bin .sub (.bin .add (.reg .x10) (.reg .x10)) e4), r11 := (.bin .sub e2 e5), r15 := e4, r16 := e5, r17 := (.bin .add (.reg .x17) (.c 0xffffffffffffffff#64)) }, [], []⟩, (.c 0x1028#64), .endOfCode, 10, 10⟩
theorem bodyRun : (symRun {} body 0x1000#64 11) = some bodyRun.res := by rfl

private def updated (s : MachineState) (base : Word) :=
  bodyRun.res.st.toState s (base + 44#64)

private theorem mask (r lo d : Word) :
    let m := (if BitVec.ult r d then 1#64 else 0#64) + (-1#64)
    (lo + lo - m, r - (m &&& d)) =
      if r < d then (lo+lo, r) else (lo+lo+1, r-d) := by
  dsimp only
  simp only [BitVec.ult_iff_lt]
  split
  · change (lo+lo-0#64, r - (0#64 &&& d)) = _
    rw [BitVec.zero_and, BitVec.sub_zero, BitVec.sub_zero]
  · change (lo+lo-(-1#64), r - (BitVec.allOnes 64 &&& d)) = _
    rw [BitVec.allOnes_and, BitVec.sub_neg]
    rfl

private theorem data (s : MachineState) (base : Word) :
    ((updated s base).getReg .x10, (updated s base).getReg .x11) =
      advance (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) := by
  exact mask _ _ _

variable {image : Image} {s : MachineState} {base : Word}

private theorem iteration (block : CodeAt image base code)
    (here : s.pc = base + 4#64) {k : Nat} (bits : k < 64)
    (count : s.getReg .x17 = BitVec.ofNat 64 (k+1)) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = (if k = 0 then base + 48#64 else base + 4#64) ∧
      t.getReg .x17 = BitVec.ofNat 64 k ∧
      (t.getReg .x10, t.getReg .x11) =
        advance (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) ∧
      RegsPreserved clobber s t ∧ t.mem = s.mem := by
  have part : CodeAt image (base + 4#64) body := CodeAt.sub block 1 10 (by decide)
  have run := symRun_reloc bodyRun rfl part s here True.intro
  rw [show bodyRun.res.pc.eval s = 4136#64 by rfl,
    bv_reloc_off base 4#64 4136#64 44#64 (by decide)] at run
  let u := updated s base
  have left : u.getReg .x17 = BitVec.ofNat 64 k := by
    change s.getReg .x17 + (-1#64) = _
    rw [count, BitVec.ofNat_add]
    exact add_neg_cancel_right _ _
  let dst := if k = 0 then base + 48#64 else base + 4#64
  have branch : fetch image u = some (.base (.BNE .x17 .x0 (-40))) :=
    (CodeAt.fetch_at block 11 0xfc089ce3 rfl _ rfl).trans rfl
  have step : ordinaryStep u (.base (.BNE .x17 .x0 (-40))) = some (u.setPC dst) := by
    change some (execInstrBr u _) = _
    rw [execInstrBr, left, show u.getReg .x0 = 0 by rfl, show u.pc = base + 44#64 by rfl]
    by_cases h : k = 0
    · subst k
      rw [if_neg (by decide), BitVec.add_assoc]
      rfl
    · have nz : BitVec.ofNat 64 k ≠ 0 := by
        intro eq
        have q := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at q
        exact h q
      unfold dst
      rw [if_pos (bne_iff_ne.mpr nz), if_neg h, BitVec.add_assoc]
      rfl
  have last : Steps image u 1 1 (u.setPC dst) := .step branch step (.refl _)
  refine ⟨_, run.trans last, rfl, left, data s base, ?_, rfl⟩
  exact SymState.regsPreserved (st := bodyRun.res.st) (by decide) s _

/-- The block falls through to the next instruction, keeping the
divisor, selected sums, table pointers and memory available. -/
structure Exit (s t : MachineState) (base : Word) : Prop where
  pc : t.pc = base + 48#64
  counter : t.getReg .x17 = 0
  regs : RegsPreserved clobber s t
  mem : t.mem = s.mem

private theorem loop (block : CodeAt image base code) {k : Nat}
    (bits : k ≤ 64)
    (here : s.pc = if k = 0 then base + 48#64 else base + 4#64)
    (count : s.getReg .x17 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s (11*k) (11*k) t ∧ Exit s t base ∧
      ∀ {z : Nat} {d : Word}, d.toNat ≤ 2^63 → s.getReg .x12 = d →
        Packed z d k (s.getReg .x10) (s.getReg .x11) →
        (t.getReg .x10).toNat = z / d.toNat ∧ (t.getReg .x11).toNat = z % d.toNat := by
  induction k generalizing s with
  | zero =>
    rw [if_pos rfl] at here
    refine ⟨s, .refl _, ⟨here, count, .refl _ _, rfl⟩, ?_⟩
    intro z d _ _ inv
    obtain ⟨q, tail, _, short, rem, pack, value⟩ := inv
    have zero : tail = 0 := by omega
    rw [zero, zero_mul, zero_add] at pack
    rw [zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero, ← pack] at value
    obtain ⟨quot, mod⟩ := (Nat.div_mod_unique (by omega : 0 < d.toNat)).mpr ⟨value.symm, rem⟩
    exact ⟨quot.symm, mod.symm⟩
  | succ k ih =>
    rw [if_neg (by omega)] at here
    obtain ⟨u, step, pc, left, data, regs, mem⟩ := iteration block here bits count
    obtain ⟨t, rest, out, correct⟩ := ih (by omega) pc left
    have total := step.trans rest
    have cost : 11 + 11*k = 11*(k+1) := by omega
    refine ⟨t, total.of_eq cost cost,
      ⟨out.pc, out.counter, fun r h => (out.regs r h).trans (regs r h), out.mem.trans mem⟩, ?_⟩
    intro z d small divisor inv
    rw [divisor] at data
    have next := inv.step bits small
    rw [← data] at next
    exact correct small ((regs .x12 (by decide)).trans divisor) next

/-- Cost and fall-through hold on all register inputs, including a zero
divisor. For division of the unsigned pair x11:x10 by x12, the strict
high-word bound ensures a positive divisor and one-word quotient. The
divisor bound keeps the doubled remainder plus the incoming bit in x11. -/
theorem run (block : CodeAt image base code) (here : s.pc = base) :
    ∃ t, Steps image s 705 705 t ∧ Exit s t base ∧
      ∀ {lo hi d : Word}, s.getReg .x10 = lo → s.getReg .x11 = hi → s.getReg .x12 = d →
        d.toNat ≤ 2^63 → hi.toNat < d.toNat →
        (t.getReg .x10).toNat = (hi.toNat * 2^64 + lo.toNat) / d.toNat ∧
        (t.getReg .x11).toNat = (hi.toNat * 2^64 + lo.toNat) % d.toNat := by
  let u := execInstrBr s (.ADDI .x17 .x0 64)
  have init : fetch image s = some (.base (.ADDI .x17 .x0 64)) := by
    unfold code body at block
    rw [block.fetch _ here]
    rfl
  have start : Steps image s 1 1 u := .step init rfl (.refl _)
  have pc : u.pc = base + 4#64 := congrArg (· + 4#64) here
  obtain ⟨t, rest, out, correct⟩ := loop (s := u) (k := 64) block le_rfl pc rfl
  refine ⟨t, start.trans rest, ⟨out.pc, out.counter, ?_, out.mem⟩, ?_⟩
  · intro r hr
    rw [out.regs r hr]
    have ne : Reg.x17 ≠ r := by rintro rfl; exact hr (by decide)
    exact MachineState.getReg_setReg_ne _ _ _ _ ne
  · intro lo hi d lower upper divisor small top
    apply correct small divisor
    change Packed _ d 64 (s.getReg .x10) (s.getReg .x11)
    rw [lower, upper]
    exact ⟨0, lo.toNat, by decide, lo.isLt, top, by simp, by simp⟩

open Uniform2752.Rank Uniform2752.Rank.WordScan Uniform2753.CountScreen

/-- The register pair agrees with the decoder's recursive word operation. -/
theorem runQuotient (block : CodeAt image base code) (here : s.pc = base)
    (z : Wide) (d : W) (lower : s.getReg .x10 = z.setWidth 64)
    (upper : s.getReg .x11 = z.extractLsb' 64 64) (divisor : s.getReg .x12 = d)
    (small : d.toNat < 2^58) (room : z.toNat < d.toNat * 2^64) :
    ∃ t, Steps image s 705 705 t ∧ Exit s t base ∧
      (t.getReg .x10, t.getReg .x11) = quotient z d := by
  have top : z.toNat / 2^64 < d.toNat := (Nat.div_lt_iff_lt_mul (by decide)).mpr room
  have high : (z.extractLsb' 64 64).toNat = z.toNat / 2^64 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (top.trans d.isLt)]
  have value : (z.extractLsb' 64 64).toNat * 2^64 + (z.setWidth 64).toNat = z.toNat := by
    rw [high, BitVec.toNat_setWidth, Nat.mul_comm, Nat.div_add_mod]
  obtain ⟨t, steps, out, correct⟩ := run block here
  obtain ⟨q, r⟩ := correct lower upper divisor (by omega) (by rwa [high])
  rw [value] at q r
  obtain ⟨a, b⟩ := quotient_eq z d small room
  exact ⟨t, steps, out, Prod.ext (BitVec.eq_of_toNat_eq (q.trans a.symm))
    (BitVec.eq_of_toNat_eq (r.trans b.symm))⟩

/-- At the output of the product scan, both arithmetic preconditions
follow from the public suffix counts and a valid rank, even in the
implicit last bucket. The two sums in x13 and x14 stay live. -/
theorem runSelected (block : CodeAt image base code) (here : s.pc = base)
    {m n : Nat} {w : Digits (m+n)} (hl : Fits (left w)) (hr : Fits (right w))
    (v : W) (z : Wide) (hv : v.toNat < 436) (hz : z.toNat < (words w v.toNat).card) :
    let p := choose (build (left w)).table (build (right w)).table v z
    let d := lookup (build (right w)).table (v-p.1)
    s.getReg .x10 = p.2.setWidth 64 → s.getReg .x11 = p.2.extractLsb' 64 64 →
      s.getReg .x12 = d → s.getReg .x13 = p.1 → s.getReg .x14 = v-p.1 →
      ∃ t, Steps image s 705 705 t ∧ Exit s t base ∧
        (t.getReg .x10, t.getReg .x11) = quotient p.2 d ∧
        t.getReg .x13 = p.1 ∧ t.getReg .x14 = v-p.1 := by
  intro p d lower upper divisor a b
  obtain ⟨_, _, small, sub⟩ := selected hl hr v z hv hz
  have room : p.2.toNat < d.toNat * 2^64 :=
    sub.trans_le (by rw [Nat.mul_comm d.toNat]; exact Nat.mul_le_mul_right _ (hl.count _).le)
  obtain ⟨t, steps, out, qr⟩ := runQuotient block here p.2 d lower upper divisor small room
  exact ⟨t, steps, out, qr, (out.regs .x13 (by decide)).trans a,
    (out.regs .x14 (by decide)).trans b⟩

#print axioms run
#print axioms runQuotient
#print axioms runSelected
end Alias29.U2752.RankDivision
