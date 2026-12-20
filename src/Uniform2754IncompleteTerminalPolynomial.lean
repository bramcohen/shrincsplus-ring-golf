import Uniform2754IncompleteTerminalCurve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold
variable {r : ℕ} {p : Schedule}

theorem Prices.linear (a : Prices r p) (c : ℚ≥0) (i n h u : ℕ) :
    Curve r (fun e => lin c (p e i) n h u) := by
  unfold lin
  apply Curve.cond
  · exact (Curve.const r c).mul (((Curve.const _ _).mul
      ((a.plain i).pow (n-u))).mul ((a.mark i).pow u))
  exact Curve.const _ _

theorem Prices.oneSlot (a : Prices r p) (rho : ℕ → ℚ≥0) (cap i h u : ℕ) :
    Curve r (fun e => spot rho (p e) cap i h u) := by
  unfold spot
  apply Curve.cond
  · exact a.linear _ _ _ _ _
  exact Curve.const _ _

theorem productCurve {x y : ℕ → Poly}
    (f : ∀ h u, Curve r (fun e => x e h u))
    (g : ∀ h u, Curve r (fun e => y e h u)) (h u : ℕ) :
    Curve r (fun e => pmul (x e) (y e) h u) := by
  unfold pmul
  refine Curve.sum fun i _ => Curve.sum fun j _ => ?_
  exact (f i j).mul (g _ _)

theorem Prices.repairs (a : Prices r p) (rho : ℕ → ℚ≥0) (cap b m h u : ℕ) :
    Curve r (fun e => _root_.Uniform2754.IncompleteEndFold.repair rho (p e) cap b m h u) := by
  unfold _root_.Uniform2754.IncompleteEndFold.repair
  generalize (List.range 4).filter (fun j => m.testBit j) = xs
  induction xs generalizing h u with
  | nil => exact Curve.const _ _
  | cons j xs ih =>
    simp only [List.foldr_cons]
    exact productCurve (x:=fun e => spot rho (p e) cap (b+j+1))
      (y:=fun e => xs.foldr (fun i acc => pmul (spot rho (p e) cap (b+i+1)) acc) pone)
      (a.oneSlot rho cap _) ih _ _

theorem Prices.guardSeedAt (a : Prices r p) (bill : ℕ → ℕ → ℚ≥0) (i : ℕ)
    (s : _root_.Uniform2754.IncompleteEndFold.End) :
    Curve r (fun e => guardSeed bill (p e i) s) := by
  unfold guardSeed
  apply Curve.cond
  · exact (Curve.const _ _).mul (a.linear _ _ _ _ _)
  exact Curve.const _ _

#print axioms Prices.repairs
#print axioms Prices.guardSeedAt
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
