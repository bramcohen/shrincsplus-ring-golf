import HT3LaunchLazyLoaded2752
import HT3LazyMissRun

/-! Statement and proofs; built by the lead before landing.

An advanced lazy state followed by a transition that misses every remaining partner runs on with one HASH block in all. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.run_of_miss {m : Mode} {h : Hash} {s s₂ x z₀ y t f z : MachineState}
    {i k j : Nat} {a : Draw} {w : List Word} {q n p steps blocks : Nat}
    (adv : Advanced m h s x z₀ y t f i k j) (b : Transition m h s₂ f z a w q n p steps blocks)
    (no : a.missed f a.remaining) :
    Runs m h t z (j+steps) ((j+147)+steps) 1 :=
  LeafAll.price_eq (LeafAll.join adv.run (b.run_of_miss no)) rfl rfl rfl

#print axioms Advanced.run_of_miss
end Alias29.U2752.HT3.Launch.Group.Lazy
