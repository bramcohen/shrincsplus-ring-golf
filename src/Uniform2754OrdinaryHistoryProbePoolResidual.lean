import Uniform2754OrdinaryHistoryProbePoolDistribution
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


local instance suffixProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {T : List Rim.Label} {B : Finset Probe}

def residual (rho : Ranks J) (w : Path) (B : Finset Probe) (s : ℕ) (T : List Rim.Label)
    (d : Rim.Draw J) := (quietTotal rho w d B s T:ℚ)/2^(44-s)

def gate (rho : Ranks J) (w : Path) (B : Finset Probe) (c : PhysicalRanks.Column) : ℚ :=
  if cleared rho w B c then 1 else 0

omit [Fintype J] in
theorem gateMean : (∑ c,gate rho w B c)=(base w rho B:ℚ) := by
  unfold gate
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,base]
  refine congrArg (fun s : Finset PhysicalRanks.Column => (s.card:ℚ)) ?_
  ext c
  rw [mem_filter,mem_filter]
  rfl

theorem finalLaw (law : helperLaw v rho) (guard : ∀ q ∈ B,∀ i,Rim.future i q) :
    decoupled v rho 40 (residual rho w B 44 []) ((base w rho B:ℚ)/1020) := by
  have h : residual rho w B 44 [] = fun d => gate rho w B d.1 := by
    funext d
    rw [residual,quietLast w d rho B guard,gate]
    split <;> norm_num
  rw [h,←gateMean]
  exact guardIndependent law _

omit [Fintype J] in
theorem endValue (guard : ∀ q ∈ B,∀ i,Rim.future i q) (r : T.length=4) (d : Rim.Draw J) :
    residual rho w B 40 T d =
    wordValue w rho 40 T (four (rho.helper d.2) 40) (gate rho w B d.1) := by
  have q := quietBlock (rho:=rho) (L:=T) (t:=40) (i:=0)
    (x:=four rho.goal 40) (y:=four (rho.helper d.2) 40) w d guard (by decide) (by omega) []
    (by rw [r];exact readFour _ _ _)
  rw [List.append_nil,r,show 40+4=44 by decide,quietLast w d rho B guard] at q
  rw [residual,q,wordValue,liveAt,gate]
  split_ifs <;> norm_num

theorem firstLaw (law : helperLaw v rho) (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (r : T.length=4) :
    decoupled v rho 36 (residual rho w B 40 T)
      (affine (labeled w 40 T) (four rho.goal 40) ((base w rho B:ℚ)/1020)) := by
  have e := lateIndependent law (fun y c => wordValue w rho 40 T y (gate rho w B c))
  have a (y : Word) : (∑ c,wordValue w rho 40 T y (gate rho w B c))/1020 =
      wordValue w rho 40 T y ((base w rho B:ℚ)/1020) := by
    rw [←gateMean]
    simp only [wordValue,liveAt,←sum_div,sum_add_distrib,sum_const,card_univ,
      PhysicalRanks.cardColumn,nsmul_eq_mul,Nat.cast_ofNat]
    split <;> first | ring1 | (simp only [sum_const_zero]; ring)
  have h := funext (endValue (rho:=rho) (w:=w) guard r)
  rw [h]
  simp only [a] at e
  simp only [wordValue,avgAffine] at e
  exact e

#print axioms firstLaw
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
