import DigitCaller
import Uniform2752UnrankSplit

/-! §3.4. Call the same half-decoder twice. The second call uses
the right rank and sum left in x11 and x14, and the second length
in x22. The descriptors and output windows are consecutive. -/

namespace Alias29.U2752.DigitCaller.Pair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank Uniform2752.Rank.WordScan
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false
set_option maxRecDepth 6000

def code : List (BitVec 32) := [
  0x018000ef,   -- jal  x1, half
  0x00058513,   -- addi x10, x11, 0
  0x00070693,   -- addi x13, x14, 0
  0x000b0a93,   -- addi x21, x22, 0
  0x008000ef,   -- jal  x1, half
  0x05c0006f]   -- jal  x0, end
  ++ DigitCaller.code

theorem code_length : code.length = 28 := rfl

def clobber : List Reg := .x1 :: DigitCaller.clobber

variable {im : Image} {s t : MachineState} {desc out m n : Nat}

private theorem alignedReturn {pc : Word} (align : pc.toNat % 4 = 0) (i : Nat) :
    (pc + BitVec.ofNat 64 (4*i)) &&& ~~~1#64 = pc + BitVec.ofNat 64 (4*i) := by
  have mask (x : Word) (hx : x &&& 1#64 = 0#64) : x &&& ~~~1#64 = x := by
    have eq := BitVec.and_or_distrib_left (x := x) (y := 1#64) (z := ~~~1#64)
    rw [BitVec.or_not_self, BitVec.and_allOnes, hx, BitVec.zero_or] at eq
    exact eq.symm
  apply mask
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change _ = 0
  omega

private def link (s : MachineState) (off : BitVec 21) :=
  (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)

private theorem linkRegs (s : MachineState) (off : BitVec 21) :
    RegsPreserved [.x1] s (link s off) := by
  intro r hr
  simp only [List.mem_singleton] at hr
  rw [link, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

private theorem jump (hc : CodeAt im s.pc code) (here : t.pc = s.pc + 20#64) :
    Steps im t 1 1 (t.setPC (s.pc + 112#64)) := by
  have op : fetch im t = some (.base (.JAL .x0 92)) :=
    (CodeAt.fetch_at hc 5 0x05c0006f rfl t here).trans rfl
  refine .step op ?_ (.refl _)
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true, execInstrBr,
    MachineState.setReg, here, BitVec.add_assoc]
  rfl

abbrev moveRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x11), r13 := (.reg .x14), r21 := (.reg .x22) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem moveRun : (symRun {} ((code.drop 1).take 3) 4096#64 3) = some moveRun.res := by rfl

structure Done (s t : MachineState) (desc out : Nat) (digits : Values n) : Prop where
  pc : t.pc = s.pc + 112#64
  cursors : Cursors t (desc + 16*n) (out + 8*n) 0
  regs : RegsPreserved clobber s t
  frame : Frame s t out n
  readback : ∀ i : Fin n, t.getMem (BitVec.ofNat 64 (out + 8*i.val)) = digits i

theorem run {l : Digits m} {r : Digits n} {a b x y : W}
    (hc : CodeAt im s.pc code)
    (aligned : out % 8 = 0) (fits : out + 8*(m+n) ≤ MEMORY_BYTES)
    (ls : Rows s out (m+n) desc l) (rs : Rows s out (m+n) (desc+16*m) r)
    (cur : Cursors s desc out m) (count : s.getReg .x22 = BitVec.ofNat 64 n)
    (leftSum : s.getReg .x13 = a) (leftRank : s.getReg .x10 = x)
    (rightSum : s.getReg .x14 = b) (rightRank : s.getReg .x11 = y)
    (hl : Fits l) (al : a.toNat < 436) (xl : x.toNat < (words l a.toNat).card)
    (hr : Fits r) (br : b.toNat < 436) (yr : y.toNat < (words r b.toNat).card) :
    let c := cost m a.toNat + cost n b.toNat + 6
    ∃ t, Steps im s c c t ∧ Done s t desc out
      (Fin.append ((build l).run a x) ((build r).run b y)) := by
  have half : CodeAt im (s.pc + 24#64) DigitCaller.code := CodeAt.sub hc 6 22 (by decide)
  have op1 : fetch im s = some (.base (.JAL .x1 24)) := (hc.fetch s rfl).trans rfl
  let u := link s 24
  have call₁ : Steps im s 1 1 u := Steps.of_jal_ra op1
  obtain ⟨p, first, ret₁⟩ := DigitCaller.run (s := u) half aligned (by omega)
    (ls.keep (fun _ _ => rfl) le_rfl (by omega))
    ⟨cur.source, cur.target, cur.count⟩ leftSum leftRank hl al xl
  have pp : p.pc = s.pc + 4#64 := ret₁.pc.trans (alignedReturn hc.2.1 1)
  have move := symRun_reloc moveRun rfl (CodeAt.sub hc 1 3 (by decide)) p pp trivial
  let q := moveRun.res.st.toState p (s.pc + 16#64)
  have mp : moveRun.res.pc.eval p + (s.pc + 4#64 - 4096#64) = s.pc + 16#64 := by
    simp only [moveRun.res, E.eval]
    exact bv_reloc_off s.pc 4#64 _ _ rfl
  rw [mp] at move
  have op2 : fetch im q = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc 4 0x008000ef rfl q rfl).trans rfl
  let v := link q 8
  have call₂ : Steps im q 1 1 v := Steps.of_jal_ra op2
  have vp : v.pc = s.pc + 24#64 := BitVec.add_assoc _ 16#64 8#64
  have next : Cursors v (desc+16*m) (out+8*m) n :=
    ⟨ret₁.cursors.source, ret₁.cursors.target, (ret₁.regs .x22 (by decide)).trans count⟩
  have frame : Frame s v out (m+n) := fun w hw => ret₁.frame w (by omega)
  obtain ⟨t, second, ret₂⟩ := DigitCaller.run (s := v) (by rw [vp]; exact half)
    (by omega) (by omega) (rs.keep frame (by omega) (by omega)) next
    ((ret₁.regs .x14 (by decide)).trans rightSum)
    ((ret₁.regs .x11 (by decide)).trans rightRank) hr br yr
  have tp : t.pc = s.pc + 20#64 := by
    rw [ret₂.pc]
    change (s.pc + 16#64 + 4#64) &&& ~~~1#64 = _
    rw [BitVec.add_assoc]
    exact alignedReturn hc.2.1 5
  have steps := (((((call₁.trans first).trans move).trans call₂).trans second).trans (jump hc tp))
  have keep₁ : RegsPreserved clobber s p :=
    (linkRegs s 24).trans ret₁.regs (by decide) (by decide)
  have moved : RegsPreserved [.x10,.x13,.x21] p q := SymState.regsPreserved rfl _ _
  have keep₂ : RegsPreserved clobber p v :=
    moved.trans (linkRegs q 8) (by decide) (by decide)
  have keep : RegsPreserved clobber s t :=
    keep₁.trans (keep₂.trans ret₂.regs (c := clobber) (by decide) (by decide))
      (by decide) (by decide)
  change Steps im s (1 + _ + 3 + 1 + _ + 1) (1 + _ + 3 + 1 + _ + 1) _ at steps
  refine ⟨_, steps.of_eq (by omega) (by omega), ⟨rfl, ?_, keep, ?_, ?_⟩⟩
  · rw [show desc + 16*(m+n) = desc+16*m+16*n by omega,
      show out + 8*(m+n) = out+8*m+8*n by omega]
    exact ⟨ret₂.cursors.source, ret₂.cursors.target, ret₂.cursors.count⟩
  · intro w hw
    exact (ret₂.frame w (by omega)).trans (frame w hw)
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine (ret₂.frame _ (Or.inl ?_)).trans (ret₁.digits i)
      unfold MEMORY_BYTES at fits
      change (BitVec.ofNat 64 (out + 8*i.val)).toNat < out + 8*m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    | right i =>
      rw [Fin.append_right, show out + 8*(Fin.natAdd m i).val = out+8*m+8*i.val by
        rw [Fin.val_natAdd]; omega]
      exact ret₂.digits i

/-- The six wrapper instructions, both count tests, both returns,
and all per-digit work. This starts after sum selection and division. -/
def charge (k total : Nat) := 10 + 15*k + 7*total

/-- Register handoff from the residual division, including the
right sum when the product scan defaults to its last bucket. -/
theorem runSelected {w : Digits (m+n)} (v : W) (z : Wide)
    (hc : CodeAt im s.pc code)
    (aligned : out % 8 = 0) (fits : out + 8*(m+n) ≤ MEMORY_BYTES)
    (ls : Rows s out (m+n) desc (left w))
    (rs : Rows s out (m+n) (desc + 16*m) (right w))
    (cur : Cursors s desc out m) (count : s.getReg .x22 = BitVec.ofNat 64 n)
    (hl : Fits (left w)) (hr : Fits (right w))
    (small : v.toNat < 436) (valid : z.toNat < (words w v.toNat).card)
    (split : let u := choose (build (left w)).table (build (right w)).table v z
             let d := lookup (build (right w)).table (v-u.1)
             (s.getReg .x10, s.getReg .x11) = quotient u.2 d ∧
               s.getReg .x13 = u.1 ∧ s.getReg .x14 = v-u.1) :
    let c := charge (m+n) v.toNat
    ∃ t, Steps im s c c t ∧ Done s t desc out (runSplit w v z) := by
  let u := choose (build (left w)).table (build (right w)).table v z
  let d := lookup (build (right w)).table (v-u.1)
  let qr := quotient u.2 d
  obtain ⟨eq, sa, sb⟩ := split
  obtain ⟨le, pos, top, sub⟩ := selected hl hr v z small valid
  have al : u.1.toNat < 436 := (BitVec.le_def.mp le).trans_lt small
  have rest : (v-u.1).toNat = v.toNat - u.1.toNat := BitVec.toNat_sub_of_le le
  have br : (v-u.1).toNat < 436 := by omega
  have room : u.2.toNat < d.toNat * 2^64 :=
    sub.trans_le (by rw [Nat.mul_comm d.toNat]; exact Nat.mul_le_mul_right _ (hl.count _).le)
  have qrOk : qr.1.toNat = u.2.toNat / d.toNat ∧ qr.2.toNat = u.2.toNat % d.toNat :=
    quotient_eq u.2 d top room
  have xl : qr.1.toNat < (words (left w) u.1.toNat).card := by
    rw [qrOk.1]
    exact (Nat.div_lt_iff_lt_mul pos).mpr sub
  have yr : qr.2.toNat < (words (right w) (v-u.1).toNat).card := by
    have div : d.toNat = (words (right w) (v-u.1).toNat).card := table_ok hr _ br
    rw [qrOk.2, ← div]
    exact Nat.mod_lt _ pos
  obtain ⟨t, steps, done⟩ := run hc aligned fits ls rs cur count
    sa (Prod.mk.inj eq).1 sb (Prod.mk.inj eq).2 hl al xl hr br yr
  have total : u.1.toNat + (v-u.1).toNat = v.toNat := by
    rw [rest, Nat.add_sub_of_le (BitVec.le_def.mp le)]
  have price : cost m u.1.toNat + cost n (v-u.1).toNat + 6 = charge (m+n) v.toNat := by
    unfold cost charge
    omega
  exact ⟨t, steps.of_eq price price, done⟩

open Uniform2752.CountScreen (layer newV) in
theorem layer_charge (l : Fin 4) :
    charge ((layer l.val).plain + 9) (newV l.val) = [3370,3112,3363,3119].getD l.val 0 := by
  fin_cases l <;> rfl

#print axioms run
#print axioms runSelected
#print axioms layer_charge
end Alias29.U2752.DigitCaller.Pair
