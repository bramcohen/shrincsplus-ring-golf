import HT3LazyMiss32Row

/-! Statement and proofs; built by the lead before landing.

A comparison at the installed frame 32 whose labels differ descends in 18 steps to the seek of its left
child, keeping all memory, given the live heap over the completed frame-65 history. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000

variable {m : Mode} {s v z : MachineState} {w : List Word} {l r : Word}

theorem Compared.miss32_down (c : Compared m v z 32 l r)
    (miss : TopSeek.label v r ≠ TopSeek.label v l)
    (seek : Seeking m s z ((addr 32+24) :: w) 32) (fields : Frames.Fields 32 s)
    (live : LiveHeap s v (parentWrites 65 ++ (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)))
    (nonroot : Frames.addr 32 ≠ v.getReg .x6)
    (room : (TopSeek.word v (addr 32) 4).ult (TopSeek.word v (addr 32) 8) = true) :
    ∃ x, Steps m.image z 18 18 x ∧ Seeking m s x ((addr 32+24) :: w) (2*32) ∧ TopSeek.Kept z x :=
  c.miss_down miss seek (miss32_row fields live nonroot room)

#print axioms Compared.miss32_down
end Alias29.U2752.HT3.Launch.Group
