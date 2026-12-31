import LeafMarkRound
import LeafMarkEnd
namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s t u : MachineState} {h : Hash} {f d k n : Nat}
structure Ready (m : Mode) (s : MachineState) (f d k : Nat) : Prop where
 pc : s.pc = m.mark
 ports : Ports s
 ends : s.getReg .x28 = 0x6000
 digit : s.getReg .x9 = BitVec.ofNat 64 d
 step : s.getReg .x29 = BitVec.ofNat 64 k
 stop : s.getReg .x23 = BitVec.ofNat 64 (last d)
 ptr : Pointers m s (index f d k)
def Runs (m : Mode) (h : Hash) (s t : MachineState) (k c b : Nat) : Prop :=
 ∀ fuel, evalWithAnswerFn h (Riscv.execute m.image (fuel+k) s) =
   (evalWithAnswerFn h (Riscv.execute m.image fuel t)).charge c b
def Outside (m : Mode) (a : Word) :=
 (a.toNat < 0x2000 ∨ 0x2060 ≤ a.toNat ∨ a.toNat = 0x2008) ∧
 (m = .sign → (a.toNat < 0x830000 ∨ 0x830000 + 16*389340 ≤ a.toNat) ∧
   (a.toNat < 0xe40000 ∨ 0xe40000 + 4*389340 ≤ a.toNat))
private theorem keep {i : Nat} (e : Effect m s t i) (hi : i < 389340) (a : Word)
  (ha : Outside m a) : t.getMem a = s.getMem a := by
 cases m with
 | keygen => exact e a
 | sign =>
   have bounds := ha.2 rfl
   have a0 := low_nat hi
   have a8 := low8_nat hi
   have ah := high_nat hi
   have aa := alignToDword_toNat (high i)
   exact Written.frame e a (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))
def dirty : List Reg := [.x6,.x9,.x13,.x14,.x15,.x20,.x24,.x29]
structure Finished (m : Mode) (s t : MachineState) (f d : Nat) : Prop where
 pc : t.pc = if d+1 < 22 then m.chain else m.tailPC
 digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
 ptr : Pointers m t (index f (d+1) 0)
 regs : RegsPreserved dirty s t
 lo : t.getMem (endpointAddr d) = t.getReg .x13
 mid : t.getMem (endpointAddr d + 8) = t.getReg .x14
 hi : t.getMem (endpointAddr d + 16) = t.getReg .x15
 frame : ∀ a, Outside m a → a ≠ endpointAddr d → a ≠ endpointAddr d + 8 →
  a ≠ endpointAddr d + 16 → t.getMem a = s.getMem a
theorem terminal (ready : Ready m s f d (last d)) (hf : f < 412) (hd : d < 22) :
  ∃ t, Steps m.image s (leftCost m + 10) (leftCost m + 13) t ∧ Finished m s t f d := by
 obtain ⟨u, su, pc, ptr, ru, effect⟩ :=
  mark ready.pc hf hd le_rfl ready.step ready.stop ready.ptr
 rw [if_pos rfl] at pc
 obtain ⟨t, ut, pt, digit, regs, lo, mid, hi, mt⟩ :=
  endpoint pc ((ru _ (by cases m <;> decide)).trans ready.digit) hd
   ((ru _ (by cases m <;> decide)).trans ready.ends)
 rw [next_chain] at ptr
 refine ⟨t, su.trans ut, pt, digit, ?_, ?_, lo.trans (regs _ (by decide)).symm,
  mid.trans (regs _ (by decide)).symm, hi.trans (regs _ (by decide)).symm, ?_⟩
 · intro sign
   rw [regs _ (by decide), regs _ (by decide)]
   exact ptr sign
 · intro r hr
   simp [dirty] at hr
   exact (regs r (by simp [hr])).trans (ru r (by cases m <;> simp [changes, hr]))
 · intro a ha n0 n8 n16
   exact (mt a n0 n8 n16).trans (keep effect (index_lt hf hd le_rfl) a ha)
#print axioms terminal
end Alias29.U2752.LeafMark
