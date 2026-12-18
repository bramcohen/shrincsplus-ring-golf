import Alias29Cube
import Alias29FastCDF
import Alias29PackedRank
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.Transform _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
def gridValue (b : ℕ) (f : ℕ → ℕ) (prodAt : Quad → ℕ) :=
  cube (cap b + 1) 4 fun t =>
    _root_.Alias29.Transform.diff 4 (cap b + 1) (fun y => f (countAt (packed b) y)) t *
      (prodAt t : ℤ)
variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ) (f : ℕ → ℕ)
def Compatible (base : ℕ) (prodAt : Quad → ℕ) :=
  ∀ t : Quad, (∀ i, t i ≤ cap b+1) → (prodAt t:ℚ) =
    ∏ j, row (offer d w (4*b) (fun _ => cap b))
      (fun j z => ((wt j z * base^Contacts.residue d w (4*b) j z : ℕ):ℚ)) t j

theorem valueEq (base : ℕ) (prodAt : Quad → ℕ) (h : Compatible d w b wt base prodAt) :
    (gridValue b f prodAt : ℚ) =
      encodeRanks d w (4*b) (fun _ => cap b) (digitAt b) wt f base := by
  rw [gridValue,cube_eq,encodeRanks]
  apply sum_congr rfl
  intro t ht
  rw [Int.cast_mul,Int.cast_natCast,h t ((inside _ _).mp ht),diffEq]
  refine congrArg (· * _) ?_
  unfold _root_.Alias29.Transform.coeff
  apply sum_congr rfl
  intro a ha
  simp only [exactCount b a ((inside _ _).mp ha)]

theorem certified (base code : ℕ) (hi lo : Quad → ℕ)
    (hh : Compatible d w b wt base hi) (hl : Compatible d w b wt 1 lo)
    (hd : ∀ j z (i : Fin 4), (d j z).digit (4*b+i.val) ≤ cap b)
    (test : gridValue b f hi = (code:ℤ)) (small : gridValue b f lo < (base:ℤ))
    (i : ℕ) (hi' : i ≤ Fintype.card H) :
    unpack base code i =
      atDegree (rankMass d w (4*b) (digitAt b) wt f) (survivors d w (4*b)) i := by
  refine rankAt d w (4*b) (fun _ => cap b) (digitAt b) wt f hd
    (fun a i => bounded b a _) base code ?_ ?_ i hi'
  · rw [← valueEq d w b wt f base hi hh,test,Int.cast_natCast]
  · rw [← valueEq d w b wt f 1 lo hl]
    exact_mod_cast small
#print axioms certified
end Short2755.Primary.RootGame.Alias29.Paths
