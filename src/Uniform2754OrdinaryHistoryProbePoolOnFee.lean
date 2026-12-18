import Uniform2754OrdinaryHistoryProbePoolOn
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


local instance nextFeeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears depart)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L T : List Rim.Label}

theorem onFee (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (p : Rim.Label) (len : i+1+L.length=4) (eq : s+i=t)
    (lo : 36 ≤ s) (hi : s+4≤44) (h₁ : 36 ≤ t) (h₂ : t < 44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.quietFee v rho (Rim.side w h₁ h₂.le (w.dir t)) (Rim.tags B t (p::(L++T))) =
      onRate i (labeled w (t+1) L) (four rho.goal s) u := by
  let r := labeled w (t+1) L
  let x := four rho.goal s
  let f : Word → ℚ := fun y => 1/2 + (2:ℚ)^i/16 * (depart (i+1) r x y:ℚ)
  let g : Word → ℚ := fun y => (2:ℚ)^i/16 * (if clears (i+1) r x y then (1:ℚ) else 0)
  rw [sideAverage v rho w guard h₁ h₂ p,←averageOn]
  refine Eq.trans ?_ ((law f g).trans ?_)
  · apply sum_congr rfl
    intro d _
    rw [sideValue,if_pos rfl,onValue d T guard len eq lo hi]
    simp only [f,g,r,x]
    ring
  apply congrArg avg
  funext y
  simp only [f,g,r,x]
  ring

def bill (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :=
  ((RimArithmetic.x i p x:ℚ) + (RimArithmetic.y i p x:ℚ) * u)/32400

theorem billStep (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) (a : Rim.Glyph) :
    bill i (a::p) x u = ((if a.2.1 then offRate i a x else 0) +
      (if a.2.2 then onRate i p x u else 0)) + bill (i+1) p x u := by
  unfold bill offRate onRate
  rw [RimArithmetic.x,RimArithmetic.y]
  split_ifs <;> push_cast <;> ring

#print axioms onFee
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
