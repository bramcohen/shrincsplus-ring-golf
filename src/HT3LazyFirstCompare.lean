import HT3LazyFirstChild
import HT3LaunchGroupCompare2752

/-! Statement and proofs; built by the lead before landing.

After the first lazy insertion into an output at an odd frame, the waiting parent compares in 25 steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {p i : Nat}

theorem Returned.first_compare (b : Returned m h s u t v z a w 0 p i) (l : Layout u a)
    (o : Output u w a.j 0 p) {j : Nat} {l' key : Word} (hj : a.j = 2*j+1)
    (pending : Group.Waiting z j l' key) (lo : 2 ≤ j) :
    ∃ y, Steps m.image z 25 25 y ∧ Group.Compared m z y j l' (word u (addr a.j) 0) := by
  have child := b.first_child l o
  rw [hj] at child ⊢
  exact child.compare pending lo

#print axioms Returned.first_compare
end Alias29.U2752.HT3.Launch.Group.Lazy
