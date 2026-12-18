import Uniform2754OrdinaryHistoryProbePoolOff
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


local instance onProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word clears depart)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe} {i s t : ℕ} {u : ℚ} {L : List Rim.Label}

omit [Fintype J] in
theorem readLater (d : Rim.Draw J) (len : i+1+L.length=4) (eq : s+i=t) :
    reading rho d.2 (t+1) (i+1) L.length (four rho.goal s) (four (rho.helper d.2) s) := by
  intro k h
  have l : i+1+k < 4 := by omega
  rw [readPoint _ _ _ l,readPoint _ _ _ l,show t+1+k=s+(i+1+k) by omega]
  exact ⟨rfl,rfl⟩

omit [Fintype J] in
theorem onValue (d : Rim.Draw J) (T : List Rim.Label)
    (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (len : i+1+L.length=4) (eq : s+i=t) (lo : 36 ≤ s) (hi : s+4≤44) :
    (quietTotal rho w d B (t+1) (L++T):ℚ) / 2^(44-t) =
      (2:ℚ)^i/16 * ((depart (i+1) (labeled w (t+1) L) (four rho.goal s)
        (four (rho.helper d.2) s):ℚ) +
      (if clears (i+1) (labeled w (t+1) L) (four rho.goal s)
        (four (rho.helper d.2) s) then (1:ℚ) else 0)*residual rho w B (s+4) T d) := by
  have q := quietBlock (rho:=rho) (t:=t+1) (L:=L) w d guard (by omega) (by omega) T
    (readLater (rho:=rho) d len eq)
  rw [show t+1+L.length=s+4 by omega] at q
  rw [q,residual]
  have power : (2:ℚ)^(44-t)*2^i=16*2^(44-(s+4)) := by
    rw [←pow_add,show 44-t+i=4+(44-(s+4)) by omega,pow_add]
    norm_num
  have factor : (2:ℚ)^i/16=2^(44-(s+4))/2^(44-t) := by
    rw [div_eq_div_iff (by norm_num) (by positivity),mul_comm,power,mul_comm]
  rw [factor]
  split <;> push_cast <;> field_simp <;> ring

#print axioms onValue
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
