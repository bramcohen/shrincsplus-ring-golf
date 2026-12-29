import RetainScatter2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Scatter
theorem vector (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (n : ℕ) :
    Atomic (fun F => vectorCost 5 u b q w i j M F n) := by
  by_cases h : w.k+w.x+n ≤ q
  · simp only [vectorCost, if_pos h]
    let coeff := fun s a t => _root_.AgeWords.read 1363 s (billVector 5 u b q w i j M n a t 1363)
    let z := fun (s : ℕ) (a : Bool) (t : Fin 4) => (a, Paired.Duty.fullStep w q (w.k+n) s
      (if s=w.k+n then 0 else t.val))
    let term := fun s a t F => coeff s a t * atTarget (z s a t) F
    have tags (s : ℕ) (a : Bool) : Atomic (fun F => ∑ t, term s a t F) :=
      sumForm univ (term s a) (fun t _ => scaleForm (single (z s a t)) (coeff s a t))
    have bits (s : ℕ) : Atomic (fun F => ∑ a, ∑ t, term s a t F) :=
      sumForm univ (fun a F => ∑ t, term s a t F) (fun a _ => tags s a)
    exact scaleForm (sumForm (range (w.k+n+1)) (fun s F => ∑ a, ∑ t, term s a t F)
      (fun s _ => bits s)) ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)))
  · simp only [vectorCost, if_neg h]
    exact zero

theorem newMass (D : Books) (i : Fin 3) (q e t : ℕ) (b : Fin 11) :
    Atomic (ingress D i q e t b) := by
  let u := Event.width i
  let V := encodeYoung q (prescribed D u q e t (b.val-1))
  let g := fun (y : Marked) (n : ℕ) (F : Cont) =>
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) F n
  exact sumForm ((allMarked q).image young) (fun y F => ∑ n ∈ range (q+1), g y n F)
    (fun y _ => sumForm (range (q+1)) (g y) (fun n _ => vector u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) n))

theorem oldMass (u b q : ℕ) (S : Finset Target) (M : Target → ℕ) :
    Atomic (fun F => dot S M (ordinaryStep u b q F)) := by
  let g := fun (z : Target) (n : ℕ) (F : Cont) =>
    vectorCost 5 u b q z.2 z.1 true (incomingWord u b q z.2) F n
  exact sumForm S (fun z F => M z * ∑ n ∈ range (q+1), g z n F)
    (fun z _ => scaleForm (sumForm (range (q+1)) (g z)
      (fun n _ => vector u b q z.2 z.1 true (incomingWord u b q z.2) n)) (M z))

def combined (D : Books) (i : Fin 3) (q e t : ℕ) (b : Fin 11)
    (S : Finset Target) (M : Target → ℕ) : Form :=
  fun F => dot S M (ordinaryStep (Event.width i) b.val q F) + ingress D i q e t b F

theorem combined_atomic (D : Books) (i : Fin 3) (q e t : ℕ) (b : Fin 11)
    (S : Finset Target) (M : Target → ℕ) :
    Atomic (combined D i q e t b S M) :=
  addForm (oldMass (Event.width i) b.val q S M) (newMass D i q e t b)

/-- No coverage assumption on unlisted states. Conservation is checked
before division, and the successor masses may be rounded upward. -/
structure Checks (L : Form) (S : Finset Target) (M : Target → ℕ) (U : ℕ) : Prop where
  total : L ones ≤ ∑ z ∈ S, L (point z)
  each : ∀ z ∈ S, L (point z) ≤ U * M z

theorem forward (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ)
    (S : ℕ → Finset Target) (M : ℕ → Target → ℕ)
    (checks : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 →
      Checks (combined D i q e t b (S b.val) (M b.val))
        (S (b.val+1)) (M (b.val+1)) (advanceUnit (Event.width i) b.val q 1)) :
    ForwardBound D R i q e t (scaledTable R i q (fun b => dot (S b) (M b))) := by
  apply naturalForward
  intro b lo hi F
  have c := checks b lo hi
  exact transfer (combined_atomic D i q e t b (S b.val) (M b.val)) _ _ _ c.total c.each F

end Scatter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
