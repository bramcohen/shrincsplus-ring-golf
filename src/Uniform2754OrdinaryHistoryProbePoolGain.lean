import Uniform2754OrdinaryHistoryProbePoolOnFee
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


local instance gainProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L T : List Rim.Label}

theorem gainBlock (guard : ∀ q ∈ B,∀ i,Rim.future i q) (V : Rim.Span)
    (len : i+L.length=4) (eq : s+i=t) (lo : 36 ≤ s) (hi : s+4≤44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.gains v rho w B V t (L++T) =
      bill i (labeled w t L) (four rho.goal s) u + Rim.gains v rho w B V (s+4) T := by
  induction L generalizing t i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i t
    simp [labeled,bill,RimArithmetic.x,RimArithmetic.y]
  | cons p L ih =>
    simp only [List.length_cons] at len
    have h₁ : 36 ≤ t := by omega
    have h₂ : t < 44 := by omega
    have length : i+1+L.length=4 := by omega
    rw [List.cons_append,Rim.gains,dif_pos (And.intro h₁ h₂.le),
      ih length (by omega),Rim.balance,offFee guard p (L++T) h₁ h₂ eq (by omega) law,
      onFee guard p length eq lo hi h₁ h₂ law,labeled,billStep]
    simp only [add_assoc]

theorem gainPrimary (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (V : Rim.Span) (len : L.length=4) (lo : 36 ≤ s) (hi : s+4≤44)
    (law : decoupled v rho s (residual rho w B (s+4) T) u) :
    Rim.gains v rho w B V s (L++T) =
      primary (labeled w s L) (four rho.goal s) u + Rim.gains v rho w B V (s+4) T := by
  exact gainBlock guard V (i:=0) (by omega) rfl lo hi law

#print axioms gainPrimary
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
