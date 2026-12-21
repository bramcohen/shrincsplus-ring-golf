import Uniform2754ChainRadiusProofJointShiftLightSixRun
/-!
UNTESTED (not built by the author).

First step of splitting the stage-0 counter fee by the class of the successor window (all-cold high-y tail or not):
a class-resolved fee and dot product, and the comparison with the scalar fee. No sorry.
-/
import Uniform2754ChainRadiusProofJointShiftLightCache
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


namespace Six

/-- UNTESTED.  A class-resolved fee: the next-stage fee of a successor of population `s` with the all-cold tail flag
`c` (`c = true`: the successor window is the all-cold high-`y` tail).  The scalar `CountFee` is the case where the fee
does not depend on `c`. -/
abbrev ClassFee := Bool → ℕ → Bool → ℕ

/-- The class-resolved dot product: `rc a c s` is the part of the line coefficient of population `s`, age flag `a`,
whose successor has class `c`. -/
def dotC (rc : Bool → Bool → ℕ → ℕ) (F : ClassFee) (k n : ℕ) : ℕ :=
  sumTo (fun s => ∑ a : Bool, ∑ c : Bool, rc a c s * F a s c) (k+n+1)

/-- If the class parts add up to the scalar coefficient and the class fee never exceeds the scalar fee `G`, the
class-resolved dot product is at most the scalar one.  So every scalar-fee statement is the special case, and
splitting only the high-`y` tail below `G` can only lower the bound. -/
theorem dotC_le (rc : Bool → Bool → ℕ → ℕ) (rate : Bool → ℕ → ℕ) (F : ClassFee) (G : CountFee) (k n : ℕ)
    (hsplit : ∀ a s, rc a true s + rc a false s = rate a s)
    (hF : ∀ a s c, F a s c ≤ G a s) :
    dotC rc F k n ≤ sumTo (fun s => rate true s * G true s + rate false s * G false s) (k+n+1) := by
  unfold dotC
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun s _ => ?_
  have key : ∀ a : Bool, rc a true s * F a s true + rc a false s * F a s false ≤ rate a s * G a s := by
    intro a
    calc rc a true s * F a s true + rc a false s * F a s false
        ≤ rc a true s * G a s + rc a false s * G a s :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (hF a s true)) (Nat.mul_le_mul_left _ (hF a s false))
      _ = rate a s * G a s := by rw [← hsplit a s]; ring
  simp only [Fintype.sum_bool]
  exact Nat.add_le_add (key true) (key false)

/-- The scalar case: a fee that does not depend on the class gives equality. -/
theorem dotC_scalar (rc : Bool → Bool → ℕ → ℕ) (rate : Bool → ℕ → ℕ) (G : CountFee) (k n : ℕ)
    (hsplit : ∀ a s, rc a true s + rc a false s = rate a s) :
    dotC rc (fun a s _ => G a s) k n = sumTo (fun s => rate true s * G true s + rate false s * G false s) (k+n+1) := by
  unfold dotC
  rw [sumTo_eq, sumTo_eq]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool]
  have h1 := hsplit true s
  have h2 := hsplit false s
  rw [← h1, ← h2]
  ring

#print axioms dotC_le
#print axioms dotC_scalar
/-- UNTESTED.  A fee indexed by the used population `S = k+x+y+z` of the window being priced (the shape w2 asks for):
`F a s S` is the fee of a successor of population `s`, age flag `a`, when the window had used population `S`. -/
abbrev SFee := Bool → ℕ → ℕ → ℕ

/-- The line dot product with the fee read at the successor used population `min q (S+n)` (`n` new arrivals). -/
def dotS (u b q S k n e : ℕ) (i j : Bool) (F : SFee) : ℕ :=
  sumTo (fun s => rate u b k n e i j s true * F true s (min q (S+n)) +
    rate u b k n e i j s false * F false s (min q (S+n))) (k+n+1)

/-- A fee that does not depend on `S` gives back the scalar dot product. -/
theorem dotS_const (u b q S k n e : ℕ) (i j : Bool) (F : SFee) (G : CountFee)
    (h : ∀ a s S', F a s S' = G a s) : dotS u b q S k n e i j F = dot u b k n e i j G := by
  unfold dotS dot
  simp only [h]

/-- An `S`-indexed fee below the scalar fee gives a dot product below the scalar one. -/
theorem dotS_le (u b q S k n e : ℕ) (i j : Bool) (F : SFee) (G : CountFee)
    (h : ∀ a s S', F a s S' ≤ G a s) : dotS u b q S k n e i j F ≤ dot u b k n e i j G := by
  unfold dotS dot
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun s _ => ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h true s _)) (Nat.mul_le_mul_left _ (h false s _))

/-- A fee monotone in `S` makes the dot product monotone in the used population `S`. -/
theorem dotS_mono (u b q k n e : ℕ) (i j : Bool) (F : SFee)
    (hm : ∀ a s S S', S ≤ S' → F a s S ≤ F a s S') {S S' : ℕ} (hS : S ≤ S') :
    dotS u b q S k n e i j F ≤ dotS u b q S' k n e i j F := by
  unfold dotS
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun s _ => ?_
  have hmin : min q (S+n) ≤ min q (S'+n) := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hm true s _ _ hmin)) (Nat.mul_le_mul_left _ (hm false s _ _ hmin))

#print axioms dotS_const
#print axioms dotS_le
#print axioms dotS_mono

/-- UNTESTED.  The fee in `dot` is read monotonically. -/
theorem dot_mono (u b k n e : ℕ) (i j : Bool) (F G : CountFee) (h : ∀ a s, F a s ≤ G a s) :
    dot u b k n e i j F ≤ dot u b k n e i j G := by
  unfold dot
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun s _ => ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h true s)) (Nat.mul_le_mul_left _ (h false s))

/-- UNTESTED.  `lineCost` is monotone in the fee. -/
theorem lineCost_mono (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F G : CountFee) (n : ℕ)
    (h : ∀ a s, F a s ≤ G a s) : lineCost u b q w i j M F n ≤ lineCost u b q w i j M G n := by
  unfold lineCost
  split_ifs
  · refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq, sumTo_eq]
    exact sum_le_sum fun e _ => Nat.mul_le_mul_left _ (dot_mono u b w.k n e i j F G h)
  · exact le_rfl

/-- UNTESTED.  The counter run with an `S`-indexed fee: arrival `n` reads the fee at `min q (S+n)`, exactly the
occupied-population bound of a full step; the rate and the line cost are unchanged. -/
def countRunS (u b q : ℕ) (F : SFee) (S : ℕ) (h : Bool) (w : Window) : ℕ :=
  sumTo (fun n => lineCost u b q w h true (incomingWord u b q w) (fun a s => F a s (min q (S+n))) n) (q+1)

/-- UNTESTED.  An `S`-indexed fee below a scalar fee gives a run below the scalar run. -/
theorem countRunS_le (u b q : ℕ) (F : SFee) (G : CountFee) (S : ℕ) (h : Bool) (w : Window)
    (hF : ∀ a s S', F a s S' ≤ G a s) : countRunS u b q F S h w ≤ countRun u b q G h w := by
  unfold countRunS countRun
  rw [sumTo_eq, sumTo_eq]
  exact sum_le_sum fun n _ => lineCost_mono u b q w h true _ _ G n (fun a s => hF a s _)

/-- UNTESTED.  A fee monotone in `S` makes the run monotone in `S`. -/
theorem countRunS_mono (u b q : ℕ) (F : SFee) (h : Bool) (w : Window)
    (hm : ∀ a s S S', S ≤ S' → F a s S ≤ F a s S') {S S' : ℕ} (hS : S ≤ S') :
    countRunS u b q F S h w ≤ countRunS u b q F S' h w := by
  unfold countRunS
  rw [sumTo_eq, sumTo_eq]
  refine sum_le_sum fun n _ => lineCost_mono u b q w h true _ _ _ n (fun a s => hm a s _ _ ?_)
  omega

/-- UNTESTED.  The `S`-indexed tagged step: the run of every tagged window of used population `S = k+x+y+z` is at most
the next stage's value `G h k S`. -/
def TaggedCountS (u b q : ℕ) (F G : SFee) : Prop :=
  ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val ≤ q →
    ∀ (ty tz : Fin 4) (h : Bool), (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
      countRunS u b q F (k.val+x.val+y.val+z.val) h ⟨k,x,y,z,0,ty,tz⟩ ≤
        G h k.val (k.val+x.val+y.val+z.val)

#print axioms dot_mono
#print axioms lineCost_mono
#print axioms countRunS_le
#print axioms countRunS_mono

end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
