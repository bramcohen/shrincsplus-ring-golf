import RankProductCode

namespace Alias29.U2752.RankProduct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false

set_option maxRecDepth 6000

section
variable {im : Image} {s t : MachineState} {a b k : Nat} {l r : Table} {v i : W} {z : Wide}

theorem Frame.extend (h : Frame s t) {st : SymState} {pc : Word}
    (hr : regFilePreserved clobber st.regs = true) (hm : st.mem = []) :
    Frame s (st.toState t pc) := by
  refine ⟨?_, fun w => (SymState.memEq_of_nil hm t pc w).trans (h.mem w)⟩
  intro j hj
  exact (SymState.regsPreserved hr t pc j hj).trans (h.regs j hj)

theorem start (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (scaled : s.getReg .x6 = BitVec.ofNat 64 (8*v.toNat))
    (lower : s.getReg .x10 = lo z) (upper : s.getReg .x11 = hi z) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = s.pc + 52#64 ∧ Live s t a b 0 v.toNat z := by
  have sub : CodeAt im s.pc setup := by
    have c := CodeAt.sub hc 0 3 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at c
    exact c
  have run := symRun_reloc setupRun rfl sub s rfl True.intro
  rw [show setupRun.res.pc.eval s = 0x1000#64 + 52#64 by rfl, bv_reloc_pc0] at run
  refine ⟨_,run,rfl,⟨⟨SymState.regsPreserved rfl _ _,fun _ => rfl⟩,?_,?_,lower,upper⟩⟩
  · exact tab.x8
  · change s.getReg .x9 + s.getReg .x6 = _
    rw [tab.x9, scaled, bv_ofNat_add]
    rfl

/-- Test the right cursor after loading its count. An exhausted scan
goes directly to the output code without a left load or multiply. -/
theorem select (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (live : Live s t a b i k z) (pc : t.pc = s.pc + 52#64)
    (hk : k < 436) (eq : (v-i).toNat = k) :
    ∃ u, Steps im t 2 2 u ∧ u.pc = (if k = 0 then s.pc + 60#64 else s.pc + 12#64) ∧
      Live s u a b i k z ∧ u.getReg .x12 = lookup r (v-i) := by
  have atLoad : CodeAt im (s.pc + 52#64) gate := CodeAt.sub hc 13 1 (by decide)
  have valid : gateRun.res.obligs t := by
    change accessValid (t.getReg .x14 + 0#64) 8 = true
    rw [BitVec.add_zero, live.right]
    exact tab.right.valid hk
  have load := symRun_reloc gateRun rfl atLoad t pc valid
  rw [show gateRun.res.pc.eval t = 4100#64 by rfl,
    bv_reloc_off s.pc 52#64 4100#64 56#64 (by decide)] at load
  let m := gateRun.res.st.toState t (s.pc + 56#64)
  let next := if k = 0 then s.pc + 60#64 else s.pc + 12#64
  have op : fetch im m = some (.base (.BNE .x14 .x9 8148#13)) :=
    (CodeAt.fetch_at hc 14 0xfc971ae3#32 rfl m rfl).trans (by rfl)
  have flag : m.getReg .x14 = m.getReg .x9 ↔ k = 0 := by
    change t.getReg .x14 = t.getReg .x9 ↔ _
    rw [live.right, live.regs _ (by decide), tab.x9, tab.right.base hk]
  have branch : Steps im m 1 1 (m.setPC next) := by
    refine Steps.step op ?_ (.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, ne_eq, flag, show m.pc = s.pc + 56#64 by rfl, BitVec.add_assoc]
    unfold next
    by_cases stop : k = 0
    · rw [if_pos stop, if_neg (not_not.mpr stop)]
      rfl
    · rw [if_neg stop, if_pos stop]
      rfl
  refine ⟨gateRun.res.st.toState t next, load.trans branch, rfl,
    ⟨live.toFrame.extend rfl rfl, live.left, live.right, live.lower, live.upper⟩, ?_⟩
  change t.getMem (t.getReg .x14) = _
  rw [live.right, live.mem]
  exact tab.right.load hk eq

theorem done (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (live : Live s t a b i k z) (pc : t.pc = s.pc + 60#64)
    (d : t.getReg .x12 = lookup r (v-i)) (hi : i.toNat < 436) (hk : k < 436)
    (eq : (v-i).toNat = k) :
    ∃ u, Steps im t 4 4 u ∧ Output s u v r (i,z) := by
  have atEnd : CodeAt im (s.pc + 60#64) finish := CodeAt.sub hc 15 4 (by decide)
  have run := symRun_reloc finishRun rfl atEnd t pc True.intro
  rw [show finishRun.res.pc.eval t = 4112#64 by rfl,
    bv_reloc_off s.pc 60#64 4112#64 76#64 (by decide)] at run
  refine ⟨_,run,⟨live.toFrame.extend rfl rfl, rfl, live.lower, live.upper, d, ?_, ?_⟩⟩
  · change (t.getReg .x13 - t.getReg .x8) >>> (3 : Nat) = i
    rw [live.left, live.regs _ (by decide), tab.x8, offset a i hi]
  · change (t.getReg .x14 - t.getReg .x9) >>> (3 : Nat) = v-i
    rw [live.right, live.regs _ (by decide), tab.x9, ← eq, offset b _ (by omega)]
end

structure Tested (s t : MachineState) (a b : Nat) (i : W) (k : Nat) (z : Wide) (x y : W) :
    Prop extends Live s t a b i k z where
  divisor : t.getReg .x12 = y
  low : t.getReg .x16 = x * y
  high : t.getReg .x17 = adjusted z x y

variable {im : Image} {s t : MachineState} {a b k : Nat} {l r : Table} {v i : W} {z : Wide}

/-- Five straight-line instructions and BLTU. Each multiply costs four. -/
theorem check (hc : CodeAt im s.pc code) (tab : Tables s a b l r)
    (live : Live s t a b i k z) (pc : t.pc = s.pc + 12#64)
    (d : t.getReg .x12 = lookup r (v-i)) (ok : i.toNat < 436) :
    ∃ u, Steps im t 6 12 u ∧
      u.pc = (if z < product l r v i then s.pc + 60#64 else s.pc + 36#64) ∧
      Tested s u a b i k z (lookup l i) (lookup r (v-i)) := by
  have sub : CodeAt im (s.pc + 12#64) test := CodeAt.sub hc 3 5 (by decide)
  have valid : testRun.res.obligs t := by
    change accessValid (t.getReg .x13 + 0#64) 8 = true
    rw [BitVec.add_zero, live.left]
    exact tab.left.valid ok
  have run := symRun_reloc testRun rfl sub t pc valid
  rw [show testRun.res.pc.eval t = 4116#64 by rfl,
    bv_reloc_off s.pc 12#64 4116#64 32#64 (by decide)] at run
  let m := testRun.res.st.toState t (s.pc + 32#64)
  let next := if z < product l r v i then s.pc + 60#64 else s.pc + 36#64
  have read : t.getMem (t.getReg .x13) = lookup l i := by
    rw [live.left, live.mem]
    exact tab.left.load ok rfl
  have upper : m.getReg .x17 = adjusted z (lookup l i) (lookup r (v-i)) := by
    change rv64_mulhu (t.getMem (t.getReg .x13)) (t.getReg .x12) +
      borrow (t.getReg .x10) (t.getMem (t.getReg .x13) * t.getReg .x12) = _
    rw [read, d, live.lower]
    rfl
  have flag : (m.getReg .x11).toNat < (m.getReg .x17).toNat ↔ z < product l r v i := by
    rw [show m.getReg .x11 = hi z from live.upper, upper]
    exact RankProduct.compare _ _ _
  have op : fetch im m = some (.base (.BLTU .x11 .x17 28#13)) :=
    (CodeAt.fetch_at hc 8 0x0115ee63#32 rfl m rfl).trans (by rfl)
  have branch : Steps im m 1 1 (m.setPC next) := by
    refine Steps.step op ?_ (.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      BitVec.ult_eq_decide, decide_eq_true_eq, flag, show m.pc = s.pc + 32#64 by rfl,
      BitVec.add_assoc]
    unfold next
    split <;> rfl
  refine ⟨testRun.res.st.toState t next, run.trans branch, rfl,
    ⟨⟨live.toFrame.extend rfl rfl, live.left, live.right, live.lower, live.upper⟩,d,?_,upper⟩⟩
  change t.getMem (t.getReg .x13) * t.getReg .x12 = _
  rw [read,d]

theorem succ_index (h : i.toNat < 436) : (i+1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : W).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]

theorem advance {x y : W} (hc : CodeAt im s.pc code)
    (live : Tested s t a b i (k+1) z x y) (pc : t.pc = s.pc + 36#64)
    (miss : ¬ z < wide x y) (ok : i.toNat < 436) :
    ∃ u, Steps im t 4 4 u ∧ u.pc = s.pc + 52#64 ∧ Live s u a b (i+1) k (z - wide x y) := by
  have sub : CodeAt im (s.pc + 36#64) skip := CodeAt.sub hc 9 4 (by decide)
  have run := symRun_reloc skipRun rfl sub t pc True.intro
  rw [show skipRun.res.pc.eval t = 4112#64 by rfl,
    bv_reloc_off s.pc 36#64 4112#64 52#64 (by decide)] at run
  obtain ⟨lower,upper⟩ := subtract z x y miss
  refine ⟨_,run,rfl,⟨live.toFrame.extend rfl rfl,?_,?_,?_,?_⟩⟩
  · change t.getReg .x13 + 8#64 = _
    rw [live.left, ptr_next, succ_index ok]
  · change t.getReg .x14 + 0xfffffffffffffff8#64 = _
    rw [live.right, ptr_prev]
  · change t.getReg .x10 - t.getReg .x16 = _
    rw [live.lower,live.low,lower]
  · change t.getReg .x11 - t.getReg .x17 = _
    rw [live.upper,live.high,upper]

end Alias29.U2752.RankProduct
