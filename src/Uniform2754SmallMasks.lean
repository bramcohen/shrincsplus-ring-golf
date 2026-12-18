import Uniform2754SmallExpand
import Uniform2754ChainBinsProduct
namespace Uniform2754.Small.Digits
open Finset ChainActive Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Paired.ChainHistory Reentry.ChainBins.Spill _root_.Alias29.Transform
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 60000

def maskValue (u b k t l r m : ℕ) (drop : Bool) (x y z w : ℕ) :=
  let v := nine u b r m (Paths.tuple4 x y z w)
  let n := k+(t+l)
  (if drop then byTime b x y z w else allTimes b x y z w) *
    (product9 n true v k t l - if drop then product9 n false v k t l else 0)

def scan (b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  let L := Paths.cap b+2
  Packed.Dense.isum (fun x => Packed.Dense.isum (fun y => Packed.Dense.isum (fun z =>
    Packed.Dense.isum (fun w => f x y z w) L) L) L) L

def side (u b k t l r m : ℕ) (drop : Bool) := scan b (maskValue u b k t l r m drop)

variable {J : Type} [Fintype J] [DecidableEq J] {s : J → Kind} {A : Finset J}
  {k t l : ℕ}

theorem scanned (u b r m : ℕ) (drop : Bool)
    (hs : NaturalKinds s) (ha : ∀ j ∈ A, s j ≠ .center)
    (hk : population s .center = k) (hl : A.card = l)
    (hJ : Fintype.card J = k + (t+l)) :
    images b (k+(t+l)) drop (entry u b r s A (bits m)) = side u b k t l r m drop := by
  rw [images,Packed.Dense.grid]
  simp only [side,scan,Packed.Dense.isum_eq]
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro z hz
  apply sum_congr rfl; intro w hw
  simp only [mem_range] at hx hy hz hw
  have hv : ∀ i, Paths.tuple4 x y z w i ≤ Paths.cap b+1 := by
    intro i
    fin_cases i
    · exact Nat.le_of_lt_succ hx
    · exact Nat.le_of_lt_succ hy
    · exact Nat.le_of_lt_succ hz
    · exact Nat.le_of_lt_succ hw
  have h (on : Bool) : poly (k+(t+l)) on (entry u b r s A (bits m) (Paths.tuple4 x y z w)) =
      product9 (k+(t+l)) on (nine u b r m (Paths.tuple4 x y z w)) k t l :=
    polySet _ _ u b r m _ _ hv hs ha hk hl hJ
  unfold evaluate
  rw [h,h]
  cases drop <;> simp [maskValue,byTimeEq,allTimesEq,wt,base]

def signed8 (f : ℕ → ℤ) :=
  f 0 - f 2 - f 4 - f 8 + f 6 + f 10 + f 12 - f 14

def result (u b k t l r : ℕ) :=
  side u b k t l r 0 false +
  if 0 < k then signed8 (fun m => side u b k t l r m true) else 0

theorem result_eq (u b r : ℕ)
    (hs : NaturalKinds s) (ha : ∀ j ∈ A, s j ≠ .center)
    (hk : population s .center = k) (hl : A.card = l)
    (hJ : Fintype.card J = k + (t+l)) :
    combine (k+(t+l)) k (gridOf u b r s A) = result u b k t l r := by
  have eq (m : ℕ) (d : Bool) := (images_eq u b r _ s A (bits m) hJ d).trans
    (scanned u b r m d hs ha hk hl hJ)
  simp only [result,signed8]
  rw [projection,←eq 0 false,←eq 0 true,←eq 2 true,←eq 4 true,←eq 8 true,←eq 6 true,
    ←eq 10 true,←eq 12 true,←eq 14 true,bits0,bits2,bits4,bits6,bits8,bits10,bits12,bits14]
  rfl

#print axioms result_eq
end Uniform2754.Small.Digits
