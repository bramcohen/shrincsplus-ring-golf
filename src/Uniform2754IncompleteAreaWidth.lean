import Uniform2754IncompleteAreaBonus
import Uniform2754IncompleteRateCut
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


theorem smallLayer (t L i : ℕ) (hi : i < Secondary.height t L) :
    (L:ℤ)*size i + 1 ≤ 513 := by
  have lim : i < 10 - Nat.clog 2 L := lt_of_lt_of_le hi (min_le_right _ _)
  have low : L ≤ 2^(Nat.clog 2 L) := Nat.le_pow_clog (by decide) L
  have bound : L * 2^i ≤ (512:ℕ) := by
    refine le_trans (Nat.mul_le_mul_right _ low) ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.clog 2 L+i ≤ 9)
  have e : (L:ℤ)*size i ≤ 512 := by unfold size; exact_mod_cast bound
  omega

theorem atCut (t L c : ℕ) (y : ℤ) (u : Spot) (age : u.1 < 11)
    (b : ℕ → Spot → ℚ) (a : ℕ) (ha : a ≤ Secondary.height t L)
    (eq : b c u = stopRate u (Secondary.height t L) a) :
    Grouped.ceiling ⟨Secondary.height t L,L,y,[]⟩ b c u =
      cutPrice y L (Secondary.height t L) c u a := by
  have nn : 0 ≤ b c u := by rw [eq]; exact stopNN u _ _
  rw [←priceCut _ _ _ _ _ _ ha,ceilingByLayer _ _ _ _ _ _ nn,eq,priceAt]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have lim := smallLayer t L i (mem_range.mp hi)
  rw [layerCount _ _ _ _ age (by omega)]

theorem areaAtHeight (v : Tilt q t (Secondary.height t L) L) (R : Roots) (r : ℕ) (p x : ℚ)
    (y : ℤ) (u : Spot) (age : u.1 < 11) (pos : 0 < L) :
    Layout.spotBonus (L:=L) exactFollow v R r p x y u =
      1 + ∑ i ∈ range (Secondary.height t L), Layout.bonusLayer (L:=L) v R r p x y u i :=
  Layout.areaByLayer (L:=L) v R r p x y u age pos fun i hi =>
    (smallLayer t L i hi).trans (by decide)

#print axioms atCut
#print axioms areaAtHeight
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
