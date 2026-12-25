import RankProductGate

/-! The product test and the subtraction are separate basic blocks.
On a hit the branch skips both subtraction and pointer updates.
Equality takes the subtraction path, as does every zero product. -/

namespace Alias29.U2752.RankProduct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false
set_option maxRecDepth 6000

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

#print axioms check
#print axioms succ_index
#print axioms advance
end Alias29.U2752.RankProduct
