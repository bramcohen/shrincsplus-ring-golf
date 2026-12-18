import Uniform2754OrdinaryHistoryProbePoolProject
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


local instance followProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {t : ℕ}

theorem followsMass (lo : 36 ≤ t) (hi : t < 44) :
    ((follows w t).card:ℚ) = 2^(43-t) := by
  have e := projectSum w lo hi (n:=44-t) (by omega) (fun _ => (1:ℚ))
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  rw [show 44-t=43-t+1 by omega,pow_succ] at e
  linarith

theorem followsCount (lo : 36 ≤ t) (hi : t < 44)
    (B : Finset Probe) (L : List Rim.Label) :
    (∑ x ∈ follows w t,if safe rho w d B (t+1) L (Rim.firstOff x w) then (1:ℚ) else 0) =
      quietTotal rho w d B (t+1) L := by
  let f := fun x => Rim.firstOff x w
  have pass (x : Center.Word) : x∈follows w t ↔ t+1 ≤ f x := by
    simp only [follows,mem_filter,mem_univ,true_and,Rim.alongIff (show t+1≤44 by omega),f]
  have h : ∀ x ∈ follows w t,f x ∈ Icc (t+1) 44 :=
    fun x hx => mem_Icc.mpr ⟨(pass x).mp hx,(Rim.firstSpec x w).2.1⟩
  rw [←sum_fiberwise_of_maps_to h,quietTotal,Nat.cast_sum]
  apply sum_congr rfl
  intro u hu
  have b := mem_Icc.mp hu
  have e : ((follows w t).filter (fun x => f x=u)).card=2^(43-u) := by
    rw [←Rim.firstCount w (show 36 ≤ u by omega) b.2]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,pass,f]
    exact and_iff_right_of_imp (by intro z;rw [z];exact b.1)
  have j : (∑ x ∈ (follows w t).filter (fun x => f x=u),
      if safe rho w d B (t+1) L (Rim.firstOff x w) then (1:ℚ) else 0) =
      ∑ _x ∈ (follows w t).filter (fun x => f x=u),
      if safe rho w d B (t+1) L u then (1:ℚ) else 0 := by
    apply sum_congr rfl
    intro x hx
    rw [show Rim.firstOff x w=u from (mem_filter.mp hx).2]
  rw [j,sum_const,nsmul_eq_mul,e]
  split <;> simp

#print axioms followsCount
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
