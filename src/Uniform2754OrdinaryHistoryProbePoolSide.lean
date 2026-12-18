import Uniform2754OrdinaryHistoryProbePoolIdleCount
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


local instance feeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] (v : J → ℚ) (rho : Ranks J) (w : Path)
variable {B : Finset Probe} {t : ℕ} {L : List Rim.Label}

def sideValue (d : Rim.Draw J) (B : Finset Probe) (t : ℕ) (p : Rim.Label)
    (L : List Rim.Label) (b : Bool) : ℚ :=
  if b=w.dir t then 1/2 + (quietTotal rho w d B (t+1) L:ℚ)/2^(44-t)
    else escapes rho d t p / 2

theorem sideAverage (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (b : Bool) :
    Rim.quietFee v rho (Rim.side w lo hi.le b) (Rim.tags B t (p::L)) =
      ∑ d : Rim.Draw J,v d.2 / 1020 * sideValue rho w d B t p L b := by
  let u := Rim.side w lo hi.le b
  have stamp : Rim.stamp u=t := Rim.sideStamp w lo hi.le b
  have which : Rim.which u=b := Rim.sideWhich w lo hi.le b
  let n := 8-u.val.1.val
  have size : t+n=44 := by unfold n; unfold Rim.stamp at stamp; omega
  unfold Rim.quietFee
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have a (z : Fin n → Bool) :
      (∀ q ∈ Rim.tags B t (p::L),¬ Rim.localTest rho u (c,z) j q) ↔
      still rho w (c,j) t b (suffixBit t z) (Rim.tags B t (p::L)) := by
    have h : Rim.readDir u (c,z)=suffixBit t z := by
      funext i
      simp only [Rim.readDir,stamp,suffixBit,n]
    simp only [Rim.localTest,stamp,if_pos hi,which,still,h]
  have e := idleCount rho w (c,j) (L:=L) guard lo hi p b size
  refine Eq.trans (b := (∑ z : Fin n → Bool,if still rho w (c,j) t b (suffixBit t z)
    (Rim.tags B t (p::L)) then (1:ℚ) else 0) * (v j / (2^n * 1020))) ?_ ?_
  · rw [sum_mul]
    apply sum_congr rfl
    intro z _
    rw [ite_mul,one_mul,zero_mul]
    exact if_congr (a z) rfl rfl
  rw [e,sideValue,show n=44-t by omega,show 44-t=43-t+1 by omega,pow_succ]
  split <;> field_simp <;> ring

#print axioms sideAverage
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
