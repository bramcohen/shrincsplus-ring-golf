import Alias29TreeBlocks
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
macro "natw" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
 simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] $(loc)?)
macro "oblw" : tactic => `(tactic| (
 repeat' with_reducible apply And.intro
 all_goals first
  | exact True.intro
  | (apply accessValid_of_nat <;> natw <;> omega)
  | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))
macro "memw" : tactic => `(tactic| (
 repeat first
  | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; natw; (try omega); done))
  | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega))
 try rfl))
abbrev coefBufA : Word := 0x5c00#64
abbrev coefBufB : Word := 0x6000#64
def htN : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
section
variable (m : Mode) {F l tree H M : Nat} {pr op : Word} {i : Nat}
end
end Alias29.Images.Tree
