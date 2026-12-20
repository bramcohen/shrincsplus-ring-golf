import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754OrdinaryGap
import Uniform2754HighSourceOrbitFirstWindow
import Uniform2754IncompleteCap
import Uniform2754IncompleteSlots
import Uniform2754IncompleteSeedForm
import Uniform2754IncompleteEndFold
import Uniform2754IncompletePath

/-!
Physical obligation of the Incomplete invoice. A row records the choices attaining
the desired upper bound, so no minimum over an empty family is needed. The data
depend on width, population and date. See docs/IncompleteRowsSound.md for the
obligations on these data. No instance of the physical comparison is assumed here.
-/
namespace Uniform2754.IncompleteRows

open Finset BlockFold IncompleteLaw IncompleteSlots
noncomputable section

/-- Rational upper roots for marked prices and geometric interpolation. -/
structure Roots where
  up : ℕ → ℚ≥0 → ℚ≥0
  sound : ∀ n x, 0 < n → x ≤ (up n x) ^ n

def blocks (b : ℕ) : IncompleteBlockFold.Block :=
  if b = 28 then block28 29 (groups IncompleteCap.cap 28 28 29)
  else block32 29 (groups IncompleteCap.cap 32 28 29)

def names (q h r : ℕ) : ℚ≥0 :=
  if r ≤ h ∧ h ≤ q then
    (r.factorial : ℚ≥0) * (q-r).descFactorial (h-r) / 2^(11*h)
  else 0

/-- At the early cuts, I first positions pay at offset zero, J at four.
The k! divisor is already in waveWt. -/
def waveWeight (R : Roots) (q a e r I J : ℕ) : ℚ≥0 :=
  names q (I+J) r * 2^(I*a + J*(a-4)) *
    ∑ l ∈ range (r+1), (I.choose (r-l) : ℚ≥0) * J.choose l *
      R.up 8 (1 / 2^((4-a)*l*e))

def wave (R : Roots) (q a e r : ℕ) (bs : List ℕ) : ℚ≥0 :=
  IncompleteBlockFold.entry 29 (waveWeight R q a e r)
    (foldVal (fun b => IncompleteBlockFold.kernel (blocks b)) bs
      (IncompleteBlockFold.seed IncompleteSeedForm.virt))

def price (R : Roots) (a e i : ℕ) : ℚ≥0 × ℚ≥0 :=
  let u : ℚ≥0 := 2^(a-i)
  ⟨u, R.up 8 (u^8 / 2^(e*(i-a) + (8-e)*min 2 (a-i)))⟩

def fee (d m : ℕ) : ℚ≥0 :=
  (IncompleteSeedForm.invoice d m : ℚ≥0) / (1020^(1+d+m) * (m.factorial : ℚ≥0))

open IncompleteEndFold in
def terminal (R : Roots) (rho : ℕ → ℚ≥0) (q b a e r : ℕ) : ℚ≥0 :=
  let p := price R a e
  let word : ℕ → Bool → Bool → WordBlock := fun i guard paid =>
    ⟨28, i, guard, p, rho, tableOf spec32 p i paid⟩
  let weight := fun h s => if s = r then names q h r else 0
  if b = 44 then
    ∑ h ∈ range 29, names q h r *
      cut44 (fun d m => fee d m / (d.factorial : ℚ≥0)) (p 0) h r
  else
    let stages := if b = 36 then chain36 (word 4 true false) (word 0 false true)
      else chain40 (word 0 true false) 28 (p 0)
    entry 28 weight (foldVal kernel stages (guardSeed (billOf fee) (p (44-b))))

/-- Chord at 8(r-1)/r on the nodes 4,6,7,8. -/
def chord (R : Roots) (r : ℕ) (z : ℕ → ℚ≥0) : ℚ≥0 :=
  if r = 0 then z 4 else if r = 1 then 0 else
    let lo := if r < 4 then 4 else if r < 8 then 6 else 7
    let hi := if r < 4 then 6 else if r < 8 then 7 else 8
    let n := 8*(r-1)-r*lo
    let d := r*(hi-lo)
    if n = 0 then z lo else R.up d (z lo ^ (d-n) * z hi ^ n)

inductive Route
  | path
  | cut (b : ℕ)

def Route.allowed (t : ℕ) : Route → Prop
  | .path => True
  | .cut b => b ∈ [28,32,36,40,44] ∧ t+11 ≤ b ∧ t+22 ≤ b+8 ∧ (b = 40 → t ≤ 23)

/-- The second source filter implies the stronger lag used by the paper. -/
theorem cut_lag {t b : ℕ} (h : Route.allowed t (.cut b)) : t+14 ≤ b := by
  have h' : t+22 ≤ b+8 := h.2.2.1
  omega

open Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754

/-- Low-load first-overlap counts in the format read by spanFirst.
Only the invoice loads require certificates. -/
structure Windows where
  counts : ℕ → ℕ
  checked : ∀ q, 4 ≤ q → q ≤ 28 → ∃ d, Cyclic.Book q (cap q) (counts q) d

open IncompletePhase in
def probe (W : Windows) (q r h : ℕ) : Dy :=
  if h ≤ 11 then dmin done (q + window q (W.counts q) (46-r) (2^h), h)
  else done

open IncompletePhase in
/-- The uncapped first-overlap projection. Flights longer than eleven
bits in the final projection are bounded by one atom per 2048 paths.
The projection consumes no direction after the cut. -/
def projection (W : Windows) (q b t : ℕ) : Dy :=
  dmul (2049, 0) (dminList (mulGo (fun h => (1, min 11 h)) 0
    (reachRow (probe W q) t (b-1-t))))

/-- The comparison to the archived dyadic is an inequality, so a
rounded row multiplier can be checked without dividing by the old value. -/
def PhaseCovers (W : Windows) (q t : ℕ) (factor : ℚ≥0) : Prop :=
  ∀ b, Route.allowed t (.cut b) →
    let new := projection W q b t
    let old := IncompletePhase.phase q b t
    (new.1 : ℚ≥0) / 2^new.2 ≤ factor * ((old.1 : ℚ≥0) / 2^old.2)

def rate (W : Windows) (R : Roots) (rho : ℕ → ℚ≥0) (q t r : ℕ) : Route → ℚ≥0
  | .path =>
    let v := IncompletePath.path q t
    if r = 0 then (v.1 : ℚ≥0) / v.2 else 0
  | .cut b =>
    let a := t+22-b
    let ph := projection W q b t
    ((ph.1 : ℚ≥0) / 2^ph.2) / 2^((b-(t+22))*(r-1)) *
      chord R r (fun e => if b = 28 then wave R q a e r [32,28]
        else if b = 32 then wave R q a e r [32]
        else terminal R rho q b a e r)

/-- Scalar envelope or degree coefficients plus the alias envelope. -/
structure Primary where
  p : ℚ≥0
  positive : 0 < p
  scalar : ℚ≥0
  degree : ℕ → ℚ≥0

def premium (M : ℕ → ℚ≥0) (q k : ℕ) (p : ℚ≥0) : ℚ≥0 :=
  (range (q+1-k)).sup fun d => M (d+k) / p^d

def Primary.mass (P : Primary) (M : ℕ → ℚ≥0) (q k : ℕ) : ℚ≥0 :=
  P.scalar * premium M q k P.p + ∑ d ∈ range (q+1-k), P.degree d * M (d+k)

/-- One tilt vector, or one marker key at fixed secondary size k.
The choice of route is shared by all marking degrees in this dot product. -/
structure Term (t : ℕ) where
  route : Route
  allowed : Route.allowed t route
  marks : ℕ → ℚ≥0

structure Row (t : ℕ) where
  windows : Windows
  roots : Roots
  rho : ℕ → ℚ≥0
  moment : ℕ → ℚ≥0
  primary : ℕ → ℕ → Primary
  forest : ℕ → ℕ → List (Term t)
  tilt : ℕ → Term t
  tiltPrice : ℕ → ℚ≥0
  tiltPos : ∀ l, 0 < tiltPrice l
  area : ℕ → ℚ≥0
  explicitForest : ℕ → Bool
  short : ∀ l, explicitForest l = true → l ≤ 8

variable {t : ℕ}

def Row.dot (A : Row t) (q : ℕ) (v : Term t) : ℚ≥0 :=
  ∑ r ∈ range (q+1), rate A.windows A.roots A.rho q t r v.route * v.marks r

def Row.atLength (A : Row t) (q l : ℕ) : ℚ≥0 :=
  if A.explicitForest l then
    ∑ k ∈ range (q+1), (A.primary l k).mass A.moment q k *
      ((A.forest l k).map (A.dot q)).sum
  else premium A.moment q 0 (A.tiltPrice l) * A.area l * A.dot q (A.tilt l)

end
end Uniform2754.IncompleteRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

open Finset Contacts Batch _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section

abbrev GapData := (j : Fin 44) → Fin 3 → Fin 28 → Row (j.val+1)

def incompleteQuote (D : GapData) : Quote := fun j k i =>
  Load.unitCap k * ((2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
    (D j k i).atLength (i.val+1) (s+1) : ℚ≥0) : ℚ)

/-- Physical comparison for a particular family of selected rows.
An arbitrary family (for example, zero moments) need not satisfy it. -/
def IncompleteRowsSound (D : GapData) : Prop :=
  ∀ (j : Fin 44), inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    occurrenceCost (gapAt j.val) k (i.val+1) ≤ incompleteQuote D j k i

/-- The remaining numerical task has exactly the normalization of physicalLow. -/
theorem incomplete_budget {D : GapData} (sound : IncompleteRowsSound D)
    {limit : ℚ} (budget : totalCost (incompleteQuote D) ≤ limit) :
    totalCost gapRows ≤ limit := by
  apply le_trans _ budget
  unfold totalCost
  rw [← arrange, ← arrange]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  apply tableMono
  intro k i
  unfold served
  split
  · rename_i h
    exact sound j h.1 k i h.2
  · exact le_rfl

#print axioms _root_.Uniform2754.IncompleteRows.cut_lag
#print axioms incomplete_budget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
