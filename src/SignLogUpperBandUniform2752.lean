import SignLogUpperBandTips2752

/-! See SignLogUpperBands2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open Uniform2752.JoinTails (widths moduli)
open UpperModel (all_join charged_join charged square fixedStep upgrade nextShape level agreeAt)
variable {c d m : ℕ} {k : Fin 3} {ds : List (ℕ × ℕ)} {dec : Ans → Label}
variable {lo hi b f g u₁ v₁ u₂ v₂ : ℕ}
open UpperModel (plain deep shallow block htZero htOne htTwo numberZero numberOne numberTwo)

def zeroBand : Band .ht0 1 8 0 2 htZero :=
  let z := (Band.squared 8 0 256 plainBand 64 (by decide) (by decide)
    (by decide +kernel)).raise 0 80 le_rfl
  let a := halfBand 0 7 0 128 z (by decide +kernel)
  let b := halfBand 0 6 0 64 a (by decide +kernel)
  let c := halfBand 0 5 0 32 b (by decide +kernel)
  let d := halfBand 0 4 0 16 c (by decide +kernel)
  let f := halfBand 0 3 0 8 d (by decide +kernel)
  let g := chargedBand 0 2 0 4 f f 2540 (by decide) (fun _ => rfl)
    (by decide) (by decide +kernel)
  chargedBand 0 1 0 2 g g 11800 (by decide) (fun _ => rfl) (by decide) (by decide +kernel)

def twoBand : Band .ht2 1 8 0 2 htTwo :=
  let z := (Band.squared 8 0 256 doubleBand 64 (by decide) (by decide)
    (by decide +kernel)).raise 2 96 le_rfl
  let a := halfBand 2 7 0 128 z (by decide +kernel)
  let b := halfBand 2 6 0 64 a (by decide +kernel)
  let c := halfBand 2 5 0 32 b (by decide +kernel)
  let d := halfBand 2 4 0 16 c (by decide +kernel)
  let f := halfBand 2 3 0 8 d (by decide +kernel)
  let g := halfBand 2 2 0 4 f (by decide +kernel)
  halfBand 2 1 0 2 g (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem zero_sides : Models .ht0 2 htZero (lhs numberZero) ∧
    Models .ht0 3 htZero (rhs numberZero) :=
  ⟨zeroBand.ok 0 le_rfl (by decide),zeroBand.ok 1 (by decide) (by decide)⟩

set_option maxHeartbeats 4000000 in
theorem two_sides : Models .ht2 2 htTwo (lhs numberTwo) ∧
    Models .ht2 3 htTwo (rhs numberTwo) :=
  ⟨twoBand.ok 0 le_rfl (by decide),twoBand.ok 1 (by decide) (by decide)⟩

#print axioms zero_sides
#print axioms two_sides
end Alias29.U2752.LogHeap.Logical.Upper
end
