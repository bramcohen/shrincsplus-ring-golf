import ReaderMeasureGate2752

/-! The actual first-read schedule on the fine index in ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (Adaptive destFull dest fillFree)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 550

namespace Site
variable {V : Type} (u : Site V) (j : Column)
abbrev layer := u.data.layer u.plan u.options u.opening

def schedule (t : Raw sub.sizes Bool) (n : ℕ) : Adaptive (A := Ans) (u.free j) n :=
  sched (schema u.layer).service (N0 u.layer (N1 (u.data.fs u.opening))) t Desk.labels
    (secret j) (uses_schema _)

theorem destination (t : Raw sub.sizes Bool) {n : ℕ} (d : Tape n) (w : Words (u.free j)) :
    destS (schema u.layer) (N0 u.layer (N1 (u.gate j w).fams)) t Desk.labels
      (secret j) (u.gate j w).T d =
    destFull (u.schedule j t n) (fillFree (u.outside j) w) d := by
  rw [u.gate_families j w] <;> rfl

end Site

namespace Book
variable {V : Type} {d : Draw} (B : Book d V) (n : ℕ)
    (t : d.I → Raw sub.sizes Bool)

def schedule (i : B.space.Fine) : Adaptive (A := Ans) (B.space.cells i) n :=
  (B.atIndex i).schedule i.2.1 (t i.1) n

def gate (b : B.space.Leaf n) :=
  (B.atIndex b.1).gate b.1.2.1 b.2.1

theorem grid_fill {Ω : Type} (Δ : Ω → Deep sub.sizes Empty)
    (tape : Ω → Tape n) (tree : Ω → Raw sub.sizes Bool)
    (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP sub.sizes Empty V)
    (b : B.space.Leaf n) (ω : Ω)
    (hΔ : Δ ω = (B.atIndex b.1).layer)
    (hd : tape ω = b.2.2) (ht : tree ω = t b.1.1)
    (hg : G ω b.1.2.1.1 b.1.2.1.2 = B.gate n b) :
    gridDestP Δ tape tree (fun _ => Desk.labels) G ω b.1.2.1.1 b.1.2.1.2 =
      fillFree (B.outside b.1) (dest (B.schedule n t b.1) b.2.1 b.2.2) := by
  unfold gridDestP
  rw [hΔ,hd,ht,hg]
  exact ((B.atIndex b.1).destination b.1.2.1 (t b.1.1) b.2.2 b.2.1).trans
    (B.after n (B.schedule n t) b)

#print axioms grid_fill
end Book
#print axioms Site.destination
end
end Uniform2752.Reader.Prep.Measure
