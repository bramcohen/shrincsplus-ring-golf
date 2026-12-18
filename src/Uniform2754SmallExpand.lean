import Uniform2754SmallSheet
import Uniform2754ChainActiveRole
import Uniform2754SmallGrid
import Uniform2754ChainBinsWeights
namespace Uniform2754.Small.Digits
open Finset ChainActive Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Paired.ChainHistory Reentry.ChainBins.Spill _root_.Alias29.Transform
open scoped Classical
noncomputable section
attribute [local instance] kindFinite
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {J : Type} [Fintype J] [DecidableEq J]

def wt (b j : ℕ) (v : ChainMask.Quad) :=
  ChainMask.weight (Paths.cap b) (Paths.vec b) (fun z => bin (Paths.radix b) z j) v

def entry (u b r : ℕ) (s : J → Kind) (A : Finset J) (S : Finset ℕ)
    (v : ChainMask.Quad) (j : J) (y : Kind) :=
  entries u b (s j) (if j ∈ A then role r else role 0) S y v

def gridOf (u b r : ℕ) (s : J → Kind) (A : Finset J) : Integral :=
  fun S a c j => layer (fun y => ∑ v ∈ box (ChainMask.top (Paths.cap b)),
    wt b j v * ((∏ i, entry u b r s A S v i (y i) : ℕ):ℤ)) a c

theorem ordinary (u b : ℕ) (s : J → Kind) :
    ints u b s false false 0 = gridOf u b 0 s ∅ := by
  funext S a c j
  simp [ints,gridOf,layer,entry,wt,ChainActive.entries,role]

theorem special (u b r : ℕ) (s : J → Kind) (x : J) :
    basisGrid u b s x (role r) = gridOf u b r s {x} := by
  funext S a c j
  simp only [basisGrid,gridOf,layer,wt,entry,mem_singleton]

def images (b size : ℕ) (drop : Bool) (E : ChainMask.Quad → J → Kind → ℕ) : ℤ :=
  ∑ v ∈ box (ChainMask.top (Paths.cap b)),
    (∑ j ∈ range 12, wt b j v * (if drop then (base:ℤ)^(j+1) else 1)) *
      evaluate size drop (E v)

theorem images_eq (u b r size : ℕ) (s : J → Kind) (A : Finset J) (S : Finset ℕ)
    (hs : Fintype.card J=size) (drop : Bool) :
    (if drop then kept size (gridOf u b r s A) S else whole size (gridOf u b r s A) S) =
    images b size drop (entry u b r s A S) := by
  have h (j : ℕ) : project size (gridOf u b r s A) S j drop =
      ∑ v ∈ box (ChainMask.top (Paths.cap b)),
        wt b j v * evaluate size drop (entry u b r s A S v) :=
    sheet _ (wt b j) (entry u b r s A S) size hs drop
  unfold images
  simp_rw [sum_mul]
  rw [sum_comm]
  cases drop
  · simp only [Bool.false_eq_true, ↓reduceIte,whole,mul_one]
    exact sum_congr rfl fun j _ => h j
  simp only [↓reduceIte,kept]
  apply sum_congr rfl; intro j _
  rw [h j,sum_mul]
  apply sum_congr rfl;intros;ring

#print axioms images_eq
end
end Uniform2754.Small.Digits
