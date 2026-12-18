import Uniform2754OrdinaryHistoryProbePoolTerms
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance offProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {z : Rim.Draw J → ℚ}

theorem readPoint (f : ℕ → ℕ) (s i : ℕ) (l : i<4) :
    (four f s)[i]?.getD 0=f (s+i) := by
  interval_cases i <;> rfl

theorem offValue (d : Rim.Draw J) (p : Rim.Label) (eq : s+i=t) (hi : i<4) :
    escapes rho d t p / 2 =
      (if (Rim.orient (w.dir t) p).1 then (0:ℚ) else 1)/2 +
      (1/2)*(if clears i [Rim.orient (w.dir t) p] (four rho.goal s)
        (four (rho.helper d.2) s) then (1:ℚ) else 0) := by
  subst t
  cases h : p.1 <;> by_cases q : rho.helper d.2 (s+i) < rho.goal (s+i) <;>
    norm_num [escapes,Rim.orient,clears,readPoint _ _ _ hi,h,q]

theorem offFee (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (p : Rim.Label) (L : List Rim.Label)
    (lo : 36 ≤ t) (hi : t < 44) (eq : s+i=t) (l : i<4)
    (law : decoupled v rho s z u) :
    Rim.quietFee v rho (Rim.side w lo hi.le (!(w.dir t))) (Rim.tags B t (p::L)) =
      offRate i (Rim.orient (w.dir t) p) (four rho.goal s) := by
  let r := Rim.orient (w.dir t) p
  let x := four rho.goal s
  let f : Word → ℚ := fun y => (if r.1 then (0:ℚ) else 1)/2 +
    (1/2)*(if clears i [r] x y then (1:ℚ) else 0)
  have h := law f (fun _ => 0)
  simp only [zero_mul,add_zero] at h
  rw [sideAverage v rho w guard lo hi p,←averageOff]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro d _
  rw [sideValue,if_neg (show (!w.dir t)≠w.dir t by cases w.dir t <;> decide)]
  exact congrArg (v d.2 / 1020 * ·) (offValue (w:=w) d p eq l)

#print axioms offFee
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
