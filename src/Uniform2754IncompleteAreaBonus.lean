import Uniform2754IncompleteAreaLayer
import Uniform2754IncompletePrefixExactArea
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
namespace Stem.Layout

variable {h : ℕ} (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ)

def layerFee (i mult : ℕ) :=
  let d := (v.base^(mult * (size (h-i-1)).toNat) - 1) * (1+x*labelPrice R r i)
  d / (1+p*d)

theorem layerTerm (i : ℕ) (a : ℤ) (s : ℚ) :
    s * v.marked R r x (i,a) / (1+p*v.marked R r x (i,a)) =
      s * (if a = 0 ∨ a = L*size i then layerFee (L:=L) v R r p x i 1
        else layerFee (L:=L) v R r p x i 2) := by
  rw [mul_div_assoc]
  simp only [Tilt.marked,OrbitLimits.delta,slotWeight,layerFee]
  split <;> rfl

def bonusLayer (y : ℤ) (u : Spot) (i : ℕ) :=
  let N := (L:ℤ)*size i
  let inside := layerFee (L:=L) v R r p x i 2
  let edge := layerFee (L:=L) v R r p x i 1
  (layerMass (11+i-u.1) (intervalStart y u i) N : ℚ) / 2^(11+i-u.1) * inside +
    (exactFollow y u (i,0) + exactFollow y u (i,N)) * (edge-inside)

theorem areaByLayer (y : ℤ) (u : Spot) (age : u.1 < 11) (pos : 0 < L)
    (small : ∀ i < h, (L:ℤ)*size i+1 ≤ 2049) :
    spotBonus (L:=L) exactFollow v R r p x y u =
      1 + ∑ i ∈ range h, bonusLayer (L:=L) v R r p x y u i := by
  unfold spotBonus Extra.bonus
  rw [slotSum]
  refine congrArg ((1:ℚ) + ·) (sum_congr rfl fun i hi => ?_)
  have hn : 0 < (L:ℤ)*size i := mul_pos (by exact_mod_cast pos) (size_pos i)
  simp only [layerTerm (L:=L) v R r p x]
  rw [weightedEnds _ hn (fun a => exactFollow y u (i,a)),layerSum y u i _ age (small i (mem_range.mp hi))]
  rfl

#print axioms areaByLayer
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
