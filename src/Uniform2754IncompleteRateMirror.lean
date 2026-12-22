import Uniform2754IncompleteRateInterval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def reflectSpot (u : Spot) : Spot := (u.1,size u.1-u.2)

theorem reflect_twice (u : Spot) : reflectSpot (reflectSpot u) = u := by
  simp [reflectSpot]

theorem oppositeStart (L y : ℤ) (u : Spot) (i : ℕ) (age : u.1 < 11) :
    intervalStart y u i + intervalStart (2048-y-L) (reflectSpot u) i =
      L*size i - size (11+i-u.1) + 1 - 2049 := by
  have eq : size u.1 * size (10-u.1+i) = 1024*size i := by
    rw [size,size,←pow_add,show u.1+(10-u.1+i) = 10+i by omega,pow_add,size]
    norm_num
  rw [show 11+i-u.1 = 10-u.1+i+1 by omega,size_succ]
  unfold intervalStart reflectSpot
  dsimp only
  linear_combination 2*eq

theorem oppositeCount (L y : ℤ) (u : Spot) (i : ℕ) (x : ℤ) (age : u.1 < 11) :
    exactFollow (2048-y-L) (reflectSpot u) (i,L*size i-x) = exactFollow y u (i,x) := by
  rw [intervalRate _ (reflectSpot u) _ _ age,intervalRate _ u _ _ age]
  simp only [show (reflectSpot u).1 = u.1 by rfl]
  have eq := oppositeStart L y u i age
  have rev : L*size i-x-intervalStart (2048-y-L) (reflectSpot u) i =
      size (11+i-u.1) - 1 - (x-intervalStart y u i) + 2049 := by omega
  have plus (n : ℕ) (a : ℤ) : residueCount n (a+2049) = residueCount n a :=
    residueSame _ (by unfold Geometry.same; omega)
  rw [rev,plus,residueMirror]

theorem oppositeHits (L y : ℤ) (u : Spot) (i : ℕ) (age : u.1 < 11) :
    (layerHits L (2048-y-L) (reflectSpot u) i).card = (layerHits L y u i).card := by
  have eq := oppositeStart L y u i age
  refine card_bij' (fun x _ => L*size i-x) (fun x _ => L*size i-x) ?_ ?_
    (by intro x _; omega) (by intro x _; omega)
  all_goals
    intro x hx
    simp only [layerHits,mem_filter,mem_Icc,hitIff _ u _ _ age,
      hitIff _ (reflectSpot u) _ _ age] at hx ⊢
    simp only [show (reflectSpot u).1 = u.1 by rfl] at hx ⊢
    omega

#print axioms oppositeHits
#print axioms oppositeCount
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
