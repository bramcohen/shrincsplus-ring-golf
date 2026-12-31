import HT3LaunchLazyVisit2752

/-! Statement and proofs; built by the lead before landing.

A visit with no pairs hands the opposite tip an ask with strictly less fuel. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Visit.zero_next {m : Mode} {h : Hash} {s u t z : MachineState} {c : Nat → Nat}
    {a : Draw} {x y : Nat} (v : Visit m h s u t z c a x y 0) (ask : Asking m u c a) :
    Asking m z (bump c a.child 1) a.otherSide ∧ Inventory s z (bump c a.child 1) ∧
      free (bump c a.child 1) a.otherSide < free c a := by
  rcases v.result with ⟨_, _, next⟩ | ⟨one, _⟩
  · have advance := v.work 1 ask.root
    rw [post, bump.zero] at advance
    have fuel := v.fuel
    exact ⟨next, advance.inventory, by omega⟩
  · exact absurd one (by decide)

#print axioms Visit.zero_next
end Alias29.U2752.HT3.Launch.Group.Lazy
