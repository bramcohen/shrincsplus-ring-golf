import SignLogUpperBandUniform2752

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
open UpperModel (index side number model Ports)

private theorem interval1_9_0 : RegionOK .ht1 9 0 0 480 1 9 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (512+j) = (1,9)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_9_0

private theorem interval1_8_240 : RegionOK .ht1 8 1 240 256 1 9 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (256+j) = (1,9)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_8_240

private theorem interval1_8_0 : RegionOK .ht1 8 1 0 240 1 69 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (256+j) = (1,69)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_8_0

private theorem interval1_7_0 : JoinOK .ht1 1 7 2 0 120 81 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (128+j) = (16,81)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_7_0

private theorem interval1_6_0 : JoinOK .ht1 1 6 3 0 60 140 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (64+j) = (17,140)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_6_0

private theorem interval1_7_120 : RegionOK .ht1 7 2 120 128 1 81 := by
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (128+j) = (1,81)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_7_120

private theorem interval1_6_60 : JoinOK .ht1 1 6 3 60 64 140 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  refine regionInterval (by decide) ?_
  intro j low high
  change LogHeap.schedule .ht1 (64+j) = (17,140)
  simp (disch := omega) only [LogHeap.schedule, if_pos, if_neg]

#print axioms interval1_6_60

set_option maxHeartbeats 5000000 in
def oneBands : Band .ht1 1 9 0 1 (htOne false) × Band .ht1 1 9 1 2 (htOne true) :=
  let low := Band.squared 9 0 480 deepBand 9 (by decide) (by decide) interval1_9_0
  let high := Band.squared 8 240 256 shallowBand 9 (by decide) (by decide) interval1_8_240
  let z := (Band.squared 8 0 240 low 69 (by decide) (by decide)
    interval1_8_0).raise 1 111 le_rfl
  let a := halfBand 1 7 0 120 z interval1_7_0
  let b := halfBand 1 6 0 60 a interval1_6_0
  let c := halfBand 1 5 0 30 b (by decide +kernel)
  let d := halfBand 1 4 0 15 c (by decide +kernel)
  let x := (Band.squared 7 120 128 high 81 (by decide) (by decide)
    interval1_7_120).raise 1 303 (by decide)
  let y := halfBand 1 6 60 64 x interval1_6_60
  let w := halfBand 1 5 30 32 y (by decide +kernel)
  let v := halfBand 1 4 15 16 w (by decide +kernel)
  let f := fixedBand 1 3 0 7 d d (by decide) (by decide +kernel)
  let g := fixedBand 1 3 7 8 d v (by decide) (by decide +kernel)
  let h := fixedBand 1 2 0 3 f f (by decide) (by decide +kernel)
  let j := fixedBand 1 2 3 4 f g (by decide) (by decide +kernel)
  ⟨fixedBand 1 1 0 1 h h (by decide) (by decide +kernel),
    fixedBand 1 1 1 2 h j (by decide) (by decide +kernel)⟩

set_option maxHeartbeats 6000000 in
theorem one_sides : Models .ht1 2 (htOne false) (lhs numberOne) ∧
    Models .ht1 3 (htOne true) (rhs numberOne) :=
  ⟨oneBands.1.ok 0 le_rfl (by decide),oneBands.2.ok 1 le_rfl (by decide)⟩

theorem sides (l : Layer) :
    Models l 2 (side (layerNumber l) false) (lhs (number (layerNumber l))) ∧
    Models l 3 (side (layerNumber l) true) (rhs (number (layerNumber l))) := by
  cases l with
  | ht0 => exact zero_sides
  | ht1 => exact one_sides
  | ht2 => exact two_sides

theorem model_lists [DecidableEq Q] (loaded : Loaded l I p) (e : Atom ↪ Q)
    (read : ∀ x, z (e x) = h (x.query (load I) (layerNumber l) p)) :
    let k := layerNumber l
    let T := model k ((number k).trans e)
    (T.rootOf z).Good (index k) → ¬ T.ovfOf z →
    ∃ M, Catalog l I h M ∧ (T.rootOf z).order (index k) <+: (line l M 1).allPairs.map pack := by
  intro k T good safe
  obtain ⟨L,R⟩ := sides l
  have mod : LogHeap.modulus l 1 = Uniform2752.CapRowBounds.rowMod (index k).val := by
    unfold k
    cases l <;> decide +kernel
  exact root_lists T z mod (fun _ => rfl)
    (L z (lhs ((number k).trans e)) I p h loaded (fun x => read (lhs (number k) x)))
    (R z (rhs ((number k).trans e)) I p h loaded (fun x => read (rhs (number k) x))) good safe

#print axioms one_sides
#print axioms sides
#print axioms model_lists
end Alias29.U2752.LogHeap.Logical.Upper
end
