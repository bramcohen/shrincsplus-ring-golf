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

/-- ReaderCostRegions2752.md. Check a constant schedule interval without
reducing the list, including its discarded prefix. -/
theorem regionInterval
    (bounds : 1 ≤ d ∧ d+1+m = height l ∧ hi ≤ 2^d ∧ hi ≤ 1024 ∧ 2^d+hi ≤ count l / 2)
    (atIndex : ∀ j, lo ≤ j → j < hi → LogHeap.schedule l (2^d+j) = (b,n)) :
    RegionOK l d m lo hi b n := by
  obtain ⟨pos,rank,off,lim,room⟩ := bounds
  refine ⟨pos,rank,off,lim,room,List.all_eq_true.mpr ?_⟩
  intro j mem
  rw [decide_eq_true_eq]
  rcases lt_or_ge j lo with lt | ge
  · exact .inl lt
  · exact .inr (atIndex j ge (List.mem_range.mp mem))

#print axioms regionInterval

private theorem interval0_8_0 : RegionOK .ht0 8 0 0 256 1 64 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht0 (256+j) = (1,64)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval0_8_0

private theorem interval0_7_0 : JoinOK .ht0 0 7 1 0 128 74 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht0 (128+j) = (16,74)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval0_7_0

private theorem interval0_6_0 : JoinOK .ht0 0 6 2 0 64 129 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht0 (64+j) = (16,129)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval0_6_0

private theorem interval2_8_0 : RegionOK .ht2 8 0 0 256 1 64 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht2 (256+j) = (1,64)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval2_8_0

private theorem interval2_7_0 : JoinOK .ht2 2 7 1 0 128 105 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht2 (128+j) = (8,105)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval2_7_0

private theorem interval2_6_0 : JoinOK .ht2 2 6 2 0 64 135 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht2 (64+j) = (32,135)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval2_6_0

def zeroBand : Band .ht0 1 8 0 2 htZero :=
  let z := (Band.squared 8 0 256 plainBand 64 (by decide) (by decide)
    interval0_8_0).raise 0 80 le_rfl
  let a := halfBand 0 7 0 128 z interval0_7_0
  let b := halfBand 0 6 0 64 a interval0_6_0
  let c := halfBand 0 5 0 32 b (by decide +kernel)
  let d := halfBand 0 4 0 16 c (by decide +kernel)
  let f := halfBand 0 3 0 8 d (by decide +kernel)
  let g := chargedBand 0 2 0 4 f f 2540 (by decide) (fun _ => rfl)
    (by decide) (by decide +kernel)
  chargedBand 0 1 0 2 g g 11800 (by decide) (fun _ => rfl) (by decide) (by decide +kernel)

def twoBand : Band .ht2 1 8 0 2 htTwo :=
  let z := (Band.squared 8 0 256 doubleBand 64 (by decide) (by decide)
    interval2_8_0).raise 2 96 le_rfl
  let a := halfBand 2 7 0 128 z interval2_7_0
  let b := halfBand 2 6 0 64 a interval2_6_0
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
