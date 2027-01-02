import VerifierRow2752
import VerifierRingPair2752
import VerifierGuard2752
import VerifierForwardPositions2752

/-! Exact costs between the sibling entry of row i and the final
ordered children. There is no pair call at the guard or after row 0. -/
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

variable {a : Accepted} {s t u v : MachineState} {h : Hash} {i j n m : Nat} {w : Word}

def blocks (a : Accepted) (i : Nat) :=
  ((List.range (i+1)).map (value a)).sum + ((List.range i).map rowCap).sum + i

def order (a : Accepted) (i : Nat) :=
  if Forward.direction (Forward.route a) i = 0 then 15 else 9

def siblingSteps (a : Accepted) (i : Nat) := 15 + 25 * value a i + order a i

def pairSteps (i : Nat) := 42 + RingPair.extra i + 27 * rowCap i

def instructions (a : Accepted) : Nat → Nat
  | 0 => siblingSteps a 0
  | i+1 => siblingSteps a (i+1) + pairSteps i + instructions a i

theorem blocks_zero (a : Accepted) : blocks a 0 = value a 0 := by
  simp [blocks]

theorem blocks_succ (a : Accepted) (i : Nat) :
    blocks a (i+1) = value a (i+1) + (1 + rowCap i) + blocks a i := by
  have add (f : Nat → Nat) (j : Nat) :
      ((List.range (j+1)).map f).sum = ((List.range j).map f).sum + f j := by
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  unfold blocks
  rw [add (value a) (i+1),add rowCap i]
  omega

theorem positive (i : Nat) : 0 < rowCap i := by
  unfold rowCap Uniform2754.Calls.cap
  split_ifs <;> decide

theorem turn (p : Forward.Position a i w) :
    RingSibling.direction w = 0 ↔ Forward.direction (Forward.route a) i = 0 := by
  rw [RingSibling.direction,← BitVec.toNat_inj,p.turn]
  rfl

/-- Each one-block HASH call has one accompanying REMU instruction.
This gives two additional ordinary cycles per block after counting
the HASH instruction in the instruction count. -/
abbrev Run (h : Hash) (s t : MachineState) (k b : Nat) :=
  Unary.Run h s t k (k+2*b) b

theorem join (p : Run h s t i n) (q : Run h t u j m) : Run h s u (i+j) (n+m) := by
  have path := p.trans q
  rw [show i+2*n+(j+2*m) = i+j+2*(n+m) by omega] at path
  exact path

theorem resume (p : Run h s t i n) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (i+132*n) n := by
  rw [p.execute,show i+2*n+130*n = i+132*n by omega]

theorem sibling_run (p : Forward.Position a i w)
    (f : FixedSegment image h (Eq t) s (RingSibling.digit w) (RingSibling.ordinary w))
    (r : ∀ fuel, evalWithAnswerFn h
      (Riscv.execute image (fuel+RingSibling.instructions w) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (RingSibling.cycles w)
          (RingSibling.digit w)) : Run h s t (siblingSteps a i) (value a i) := by
  have digit : RingSibling.digit w = value a i := p.value
  have o : RingSibling.orderCost w = order a i := by
    simp only [RingSibling.orderCost,order,turn p]
  rw [RingSibling.ordinary,digit,o] at f
  simp only [RingSibling.instructions,RingSibling.cycles,digit,o] at r
  refine ⟨?_,fun fuel => ?_⟩
  · rw [siblingSteps,show 15+25*value a i+order a i+2*value a i =
      15+27*value a i+order a i by omega]
    exact f
  · rw [siblingSteps,r fuel,show 15+25*value a i+order a i+2*value a i+130*value a i =
      15+157*value a i+order a i by omega]

theorem pair_run (p : RingPair.Done h s t i) : Run h s t (42+RingPair.extra i) 1 := by
  refine ⟨?_,fun fuel => ?_⟩
  · rw [show 42+RingPair.extra i+2*1 = 44+RingPair.extra i by omega]
    exact p.segment
  · rw [p.execute,show 42+RingPair.extra i+2*1+130*1 = 174+RingPair.extra i by omega]

theorem unary_run (p : Unary.Run h s t (27*n) (29*n) n) : Run h s t (27*n) n := by
  rw [show 29*n=27*n+2*n by omega] at p
  exact p

end Alias29.U2752.Verifier.RingWalk
