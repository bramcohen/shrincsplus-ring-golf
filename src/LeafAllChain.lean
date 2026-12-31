import LeafFoldChains
import LeafToMark2752
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000
def signed (m : Mode) : Bool := decide (m = .sign)
theorem image_eq (m : Mode) : LeafPoly.image (signed m) = m.image := by cases m <;> rfl
theorem chain_eq (m : Mode) : LeafPoly.chain (signed m) = m.chain := by cases m <;> rfl
theorem mark_eq (m : Mode) : LeafPoly.mark (signed m) = m.mark := by cases m <;> rfl
theorem leaf_eq (m : Mode) : LeafPoly.leaf (signed m) = m.leaf := by cases m <;> rfl
variable {m : Mode} {s t u : MachineState} {h : Hash}
 {a b c x y z : Nat} {f k d : Nat}
def loopRegs := LeafPoly.chainRegs ++ Fold.modified
def OutsideLoop (m : Mode) (p : Word) :=
 Outside m p ∧ (p.toNat < 0x6000 ∨ 0x6210 ≤ p.toNat)
structure AtChain (m : Mode) (s : MachineState) (f k d : Nat) : Prop where
 pc : s.pc = if d < 22 then m.chain else m.tailPC
 ports : Ports s
 top : s.getReg .x8 = LeafPoly.coeff k
 ends : s.getReg .x28 = 0x6000
 digit : s.getReg .x9 = BitVec.ofNat 64 d
 ptr : Pointers m s (index f d 0)
private theorem stop (hd : d < 22) :
  LeafPoly.lastStep (BitVec.ofNat 64 d) = BitVec.ofNat 64 (last d) := by
 unfold LeafPoly.lastStep last
 simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt (show d < 2^64 by omega), show (1 : Word).toNat = 1 from rfl]
 by_cases h : d = 0
 · subst d; rfl
 · rw [if_neg (by omega), if_neg h]
   rfl
theorem prepare (cur : AtChain m s f k d) (hd : d < 22) (pos : 0 < k) (bound : k ≤ 25) :
  ∃ t, Steps m.image s (22+46*k) (25+67*k) t ∧
    LeafPoly.ChainExit s t (signed m) k ∧ Ready m t f d 0 := by
 have pc := cur.pc.trans (if_pos hd)
 obtain ⟨t, run, out⟩ := LeafPoly.chain_run (pc.trans (chain_eq m).symm) pos bound
  cur.top cur.ports.input
 rw [image_eq] at run
 have r := out.regs
 refine ⟨t, run, out, out.pc.trans (mark_eq m), ⟨(r _ (by decide)).trans cur.ports.mode,
  (r _ (by decide)).trans cur.ports.input, (r _ (by decide)).trans cur.ports.len,
  (r _ (by decide)).trans cur.ports.output, (r _ (by decide)).trans cur.ports.radix⟩,
  (r _ (by decide)).trans cur.ends, (r _ (by decide)).trans cur.digit, out.step, ?_, ?_⟩
 · rw [out.last, cur.digit, stop hd]
 · intro sign
   rw [r _ (by decide), r _ (by decide)]
   exact cur.ptr sign
def calls (d : Nat) := last d
def instr (m : Mode) (d : Nat) :=
 if h : d < 22 then (chainPrice m ⟨d,h⟩).1 else 0
def ordinary (m : Mode) (d : Nat) :=
 if h : d < 22 then (chainPrice m ⟨d,h⟩).2 else 0
end Alias29.U2752.LeafAll
