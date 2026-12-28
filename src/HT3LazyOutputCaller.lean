import HT3LaunchLazyTable2752

/-! Statement and proofs; built by the lead before landing.

The caller link of the output, the doubleword at the frame of the parent plus 8, is not touched by the
two writes of the pair call at the frame of the node and at its state word: the frame of the parent
lies below the frame of the node and the link is 8 bytes above its base, so it is untouched for the
extended list of writes. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u : MachineState} {a : Draw} {w : List Word} {n p : Nat}

theorem Output.caller_after (l : Layout u a) (o : Output u w a.j n p) :
    untouched (addr a.j :: (addr a.j + 24) :: w) (addr (a.j/2) + 8) := by
  have nd := o.caller
  unfold untouched at nd ⊢
  obtain ⟨lo,hi,ne⟩ := nd
  refine ⟨lo,hi,?_⟩
  simp only [List.mem_cons, not_or] at ne ⊢
  obtain ⟨n1,n2,n3⟩ := ne
  have h1 := l.lo
  have h2 := l.hi
  have c := Frames.addr_nat (j := a.j) (by omega)
  have d := Frames.addr_nat (j := a.j/2) (by omega)
  have st := l.state
  have eight : (8 : Word).toNat = 8 := rfl
  have sum : (addr (a.j/2) + 8).toNat = (addr (a.j/2)).toNat + 8 :=
    BitVec.toNat_add_of_lt (by omega)
  refine ⟨n1,n2,?_,?_,n3⟩
  · intro e
    have := congrArg BitVec.toNat e
    omega
  · intro e
    have := congrArg BitVec.toNat e
    omega

#print axioms Output.caller_after
end Alias29.U2752.HT3.Launch.Group.Lazy
