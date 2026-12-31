import Alias29TreeDigits
import Alias29PkCalls
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (memEval_eq_of_ne writeHash_getMem_words writeHash_getMem_ne)
open Alias29.Images.Tree (htN)

def joinAns : List (BitVec 256) → Nat
  | [] => 0
  | a :: as => a.toNat + 2 ^ 256 * joinAns as
@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by cases r <;> rfl
/-! ### The answers as limbs -/

theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
  | [] => by simp [joinAns]
  | a :: as => by
    have h := joinAns_lt as
    have ha := a.isLt
    rw [joinAns, List.length_cons, show 64 * (4 * (as.length + 1)) = 256 + 64 * (4 * as.length) by ring, pow_add]
    generalize 2 ^ (64 * (4 * as.length)) = B at *
    omega

theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
  | a :: as, 0, i, _, hi => by
    apply BitVec.eq_of_toNat_eq
    rw [joinAns, List.getD_cons_zero, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases i <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] <;> omega
  | a :: as, j + 1, i, hj, hi => by
    have ha := a.isLt
    rw [List.getD_cons_succ, ← joinAns_limb as j i (by simpa using hj) hi, joinAns, show 64 * (4 * (j + 1) + i) = 256 + 64 * (4 * j + i) by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
def coefsM (seed : BitVec 128) (l tree g : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns as))

#print axioms writeHash_pc
#print axioms writeHash_getReg
#print axioms joinAns_lt
#print axioms joinAns_limb
end Alias29.Images.FieldTree
