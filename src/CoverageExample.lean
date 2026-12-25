import CoverageRun
import CoverageDraw

/-! Exercise both row shapes and both outputs of the reference routine.
The machine starts at entry with the constants and digit array populated. -/

namespace Alias29.U2752.VerifyCoverage.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen Uniform2752.CountScreen.Coverage
open Uniform2753.CountScreen (Row)
set_option autoImplicit false
set_option maxRecDepth 4500

def image : Image := ⟨code, []⟩

def start (l : Nat) (d : (layer l).Word) : MachineState where
  pc := 0x1000
  regs
    | .x1 => 0x1050
    | .x10 => 0x2000
    | .x11 => 0x2100
    | _ => 0
  mem w :=
    let k := w.toNat
    if k = 0x2000 then spread
    else if k = 0x2008 then required l
    else if k < 0x2100 then adjusted l ⟨((k - 0x2010) / 8) % 9, Nat.mod_lt _ (by decide)⟩
    else digit l d ⟨((k - 0x2100) / 8) % 9, Nat.mod_lt _ (by decide)⟩

theorem loaded (l : Nat) (d : (layer l).Word) : Input (start l d) l d := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ?_⟩
  · exact (by decide : accessValid 0x2000 8 = true)
  · exact (by decide : accessValid 0x2008 8 = true)
  change Rows (start l d) l d 0x2000 0x2100 [0,1,2,3,4,5,6,7,8]
  simp only [Rows, Reads]
  repeat' first | exact True.intro | rfl | constructor

theorem call {l : Nat} (hl : l < 4) (d : (layer l).Word) (hd : (layer l).Valid d) :
    ∃ t, Steps image (start l d) 116 143 t ∧ Output (start l d) (wide l d) t :=
  run (CodeAt.self code (by decide)) hl hd (loaded l d)

/-- Only the last absorbing chain runs. Length nine misses pair 5,
the last ordinary pair in its rotation. Length ten reaches it. The short first
digit already counts as a zero start at 41. -/
def edge (depth extra : Nat) : (layer 3).Word := fun i =>
  match i.val with
  | 0 => 41
  | 1 => 42
  | 2 => 41 + extra
  | 3 => 30 - depth - extra
  | 21 => depth
  | k => if k < 13 then 27 else 0

theorem boundary :
    (layer 3).Valid (edge 9 0) ∧ wide 3 (edge 9 0) = false ∧
    (layer 3).Valid (edge 10 0) ∧ strict 3 (edge 10 0) = true ∧
    (layer 3).Valid (edge 10 1) ∧ wide 3 (edge 10 1) = true ∧
    zeros 3 (edge 10 1) = 3 ∧ strict 3 (edge 10 1) = false := by
  unfold Row.Valid
  decide +kernel

theorem missing : ∀ p < 10,
    ((scan 3 (edge 9 0) (List.finRange 9) 0).getLsbD (5*p+4) = true ↔ p ≠ 5) := by
  decide +kernel

theorem reject : ∃ t, Steps image (start 3 (edge 9 0)) 116 143 t ∧
    Output (start 3 (edge 9 0)) false t := by
  rw [← boundary.2.1]
  exact call (by decide) _ boundary.1

theorem accept : ∃ t, Steps image (start 3 (edge 10 1)) 116 143 t ∧
    Output (start 3 (edge 10 1)) true t := by
  rw [← boundary.2.2.2.2.2.1]
  exact call (by decide) _ boundary.2.2.2.2.1

/-- The first nine flags suffice on HT0, including at digit 53. -/
def even : (layer 0).Word := fun i =>
  if i.val = 20 then 53 else if i.val = 0 then 2 else 20

theorem even_ok : (layer 0).Valid even ∧ wide 0 even = true ∧ strict 0 even = true := by
  unfold Row.Valid
  decide +kernel

#print axioms loaded
#print axioms call
#print axioms boundary
#print axioms missing
#print axioms reject
#print axioms accept
#print axioms even_ok
end Alias29.U2752.VerifyCoverage.Example
