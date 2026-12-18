import Uniform2754BlockFoldGeneric
import Uniform2754WorkerThreeCubic
import Alias29ContactsPairWindow

namespace Uniform2754.ThreeFold
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open BlockFold ThreeCubic Finset

/- Ordered coefficients, dual to the census. The extra coordinate is the
A degree. B,C,D are demands, not capped ages of a physical history. -/
abbrev State := Window × ℕ
def row (k a B C D : ℕ) : State := (⟨k,B,C,D,0,0,0⟩,a)

abbrev Values := Vec State ℚ

/-- Discount each selected fourth-window label by 1/3. -/
def phi (c d l : ℕ) : ℚ :=
  ∑ s ∈ range (min d l + 1), (c.choose (l-s) : ℚ) * d.choose s / 3^s

/-- Invert the U scatter in pack_transfer.cpp:
j of the L draws come from u, the other L-j from c+d. -/
def contract (T : Values) (i L x y z : ℕ) : ℚ :=
  ∑ j ∈ range (L+1), ∑ c ∈ range (z+(L-j)+1),
    (L.factorial : ℚ) * (y+j).choose j * phi c (z+(L-j)-c) (L-j) *
      T (row i x (y+j) c (z+(L-j)-c))

theorem contract_mono {T V : Values} (h : Vle T V) (i L x y z : ℕ) :
    contract T i L x y z ≤ contract V i L x y z := by
  unfold contract
  refine sum_le_sum fun j _ => sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _) ?_
  unfold phi
  positivity

/-- Merged rank kernel W and ordered four-slot polynomial Z. The latter
is indexed by block, penalty group, mask, population, degree, late and early. -/
structure Rates where
  rank : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  slot : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  rank_nn : ∀ b m k a i, 0 ≤ rank b m k a i
  slot_nn : ∀ b g m a j l e, 0 ≤ slot b g m a j l e

def band (h : ℕ) : ℕ := if h ≤ 5 then 0 else if h ≤ 12 then 1 else 2

/-- One contribution to P. e is the early degree, p the other part of
the slot degree. At block 32, x=0 and the y demand is merged into B. -/
def piece (R : Rates) (b k A B C D e p l m i r : ℕ) (T : Values) : ℚ :=
  let a := k+(A-e)
  let x := if b = 32 then 0 else B-p
  let y := if b = 32 then B-p else C
  let g := band (l+r+y+D)
  R.rank b m k (A-e) i * R.slot b g m a (e+p) l e *
    (a-i).choose r / (2:ℚ)^((if b = 32 then 8 else 9)*r) *
    contract T i (l+r) x y D

def kernel (H : ℕ) (R : Rates) (b : ℕ) : Kernel State ℚ := fun T s =>
  let w := s.1
  let A := s.2
  if w.k+A+w.x+w.y+w.z ≤ H ∧ w.tx+w.ty+w.tz = 0 ∧
      (b = 32 → w.y = 0) ∧ (28 ≤ b → w.z = 0) then
    ∑ e ∈ range (A+1), ∑ p ∈ range (w.x+1), ∑ l ∈ range (e+p+1),
      ∑ m ∈ range 16, ∑ i ∈ range (w.k+(A-e)+1), ∑ r ∈ range (w.k+(A-e)-i+1),
        piece R b w.k A w.x w.y w.z e p l m i r T
  else 0

theorem mono (H : ℕ) (R : Rates) (b : ℕ) : Mono (kernel H R b) := by
  intro T V h s
  unfold kernel
  dsimp only
  split
  · iterate 6 refine sum_le_sum fun _ _ => ?_
    unfold piece
    dsimp only
    apply mul_le_mul_of_nonneg_left (contract_mono h _ _ _ _ _)
    exact div_nonneg (mul_nonneg (mul_nonneg (R.rank_nn ..) (R.slot_nn ..))
      (by positivity)) (by positivity)
  · exact le_rfl

def seed (H : ℕ) (terminal : ℕ → ℕ → ℚ) : Values := fun s =>
  let w := s.1
  if s.2+w.y+w.z+w.tx+w.ty+w.tz = 0 ∧ w.k+w.x ≤ H then terminal w.k w.x else 0

def blocks (j : ℕ) := [32,28,24,20].filter fun b => j < b

def lag (j : ℕ) := (4-(j+1)%4)%4

def weight (H j : ℕ) (pre : ℕ → ℕ → ℚ) (s : State) : ℚ :=
  let w := s.1
  let U := H-w.k-3
  ∑ n ∈ range 4, ∑ l ∈ range (4-n),
    let f := s.2+w.x+w.y-n
    let d := w.z-l
    if w.k+3 ≤ H ∧ n ≤ w.x+w.y ∧ l ≤ w.z ∧ f+d ≤ U then
      pre w.k f * grouped (lag j) n l w.x w.y * w.z.descFactorial l *
        (U-f).descFactorial d / 2048^(n+w.z)
    else 0

theorem weight_nn (H j : ℕ) {pre : ℕ → ℕ → ℚ} (hp : ∀ k f, 0 ≤ pre k f)
    (s : State) : 0 ≤ weight H j pre s := by
  unfold weight
  dsimp only
  refine sum_nonneg fun n _ => sum_nonneg fun l _ => ?_
  split
  · have := hp s.1.k (s.2+s.1.x+s.1.y-n)
    positivity
  · exact le_rfl

/-- Only the 5-simplex used by pack_join, after dropping its padding layer. -/
def start (H : ℕ) : Finset State :=
  (range (H+1)).biUnion fun k => (range (H-k+1)).biUnion fun a =>
    (range (H-k-a+1)).biUnion fun B => (range (H-k-a-B+1)).biUnion fun C =>
      (range (H-k-a-B-C+1)).image (row k a B C)

def price (H j : ℕ) (pre : ℕ → ℕ → ℚ) (T : Values) :=
  EntryMix (start H) (weight H j pre) T

/-- The suffix gets one more padding layer than the join. The parameters
are unrounded, before the load weight and enlargement. -/
def direct (q j : ℕ) (R : Rates) (pre terminal : ℕ → ℕ → ℚ) :=
  price (q+1) j pre
    (foldVal (kernel (q+2) R) (blocks j) (seed (q+2) terminal))

theorem direct_le (q j : ℕ) (R : Rates) {pre terminal : ℕ → ℕ → ℚ}
    (hp : ∀ k f, 0 ≤ pre k f) {top : Values}
    (h : Reach (kernel (q+2) R) (blocks j) (seed (q+2) terminal) top) :
    direct q j R pre terminal ≤ price (q+1) j pre top :=
  fold_bound _ (mono _ R) _ _ _ (fun s _ => weight_nn _ _ hp s) h

#print axioms mono
#print axioms direct_le
end Uniform2754.ThreeFold
