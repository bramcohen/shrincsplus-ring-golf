import VerifierRingWalkPair

/-! Descend from the sibling of row i through all the lower rows.
The result consists of two ordered labels at the owner opening. -/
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

variable {a : Accepted} {s t u v : MachineState} {h : Hash} {i j n m : Nat} {w : Word} {d : Inputs} {x : Node} {p : Node × Node}

theorem walk (f : Ready a d s i x) (hi : i < 46) (h : Hash) :
    ∃ t, Run h s t (instructions a i) (blocks a i) ∧ Keep s t ∧
      RingSibling.Next t 0 ∧ RingSibling.Ports t ∧ children t = descend h a d i x := by
  induction i generalizing s x with
  | zero =>
    rw [instructions,blocks_zero,descend]
    exact f.sibling hi h
  | succ i ih =>
    obtain ⟨u,side,frame,next,ports,order⟩ := f.sibling hi h
    obtain ⟨v,active,kept,r⟩ :=
      (f.toKnown.keep frame).pair (by omega) next ports order h
    obtain ⟨t,tail,last,exit,out,labels⟩ := ih r (by omega)
    rw [instructions,blocks_succ,descend]
    exact ⟨t,join (join side active) tail,(frame.trans kept).trans last,exit,out,labels⟩

end Alias29.U2752.Verifier.RingWalk
