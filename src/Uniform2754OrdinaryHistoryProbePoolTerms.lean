import Uniform2754OrdinaryHistoryProbePoolSide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J}

theorem distribution (law : helperLaw v rho)
    (f : Word → Word → PhysicalRanks.Column → ℚ) :
    (∑ d : Rim.Draw J,v d.2 / 1020 * f (four (rho.helper d.2) 36) (four (rho.helper d.2) 40) d.1) =
    avg (fun x => avg (fun y => (∑ c,f x y c)/1020)) := by
  rw [←law (fun x y => (∑ c,f x y c)/1020),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  simp only
  rw [←mul_sum]
  ring

theorem avgFixed (a : ℚ) : avg (fun _ => a)=a := by
  rw [←uniformLast]
  simp [sum_const,nsmul_eq_mul]

theorem avgLinear (a b : ℚ) (f : Word → ℚ) :
    avg (fun x => a+b*f x) = a+b*avg f := by
  rw [←uniformLast,←uniformLast f,sum_add_distrib,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

def decoupled (v : J → ℚ) (rho : Ranks J) (t : ℕ) (z : Rim.Draw J → ℚ) (u : ℚ) :=
  ∀ f g : Word → ℚ,
    (∑ d : Rim.Draw J,v d.2 / 1020 *
      (f (four (rho.helper d.2) t) + g (four (rho.helper d.2) t)*z d)) =
    avg (fun x => f x+g x*u)

theorem columnLin (f : PhysicalRanks.Column → ℚ) (a b : ℚ) :
    (∑ c : PhysicalRanks.Column,(a+b*f c))/1020 = a+b*((∑ c,f c)/1020) := by
  rw [sum_add_distrib,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,card_univ,PhysicalRanks.cardColumn,Nat.cast_ofNat]
  ring

theorem guardIndependent (law : helperLaw v rho) (z : PhysicalRanks.Column → ℚ) :
    decoupled v rho 40 (fun d => z d.1) ((∑ c,z c)/1020) := by
  intro f g
  rw [distribution law (fun _ y c => f y+g y*z c)]
  simp only [columnLin,avgFixed]

theorem lateIndependent (law : helperLaw v rho) (z : Word → PhysicalRanks.Column → ℚ) :
    decoupled v rho 36 (fun d => z (four (rho.helper d.2) 40) d.1)
      (avg (fun y => (∑ c,z y c)/1020)) := by
  intro f g
  rw [distribution law (fun x y c => f x+g x*z y c)]
  simp only [columnLin,avgLinear]

#print axioms lateIndependent
end Seam.Pool
end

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

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word clears depart exits lose)
theorem hitsMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) :
    avg (fun y => if clears i p x y then 1 else 0) = (lose i p x:ℚ)/2025 := by
  unfold avg lose
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    split <;> simp

theorem weightedMean (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (depart i p x y:ℚ) + (if clears i p x y then (1:ℚ) else 0)*u) =
      ((exits i p x:ℚ) + (lose i p x:ℚ)*u)/2025 := by
  unfold avg lose exits
  apply congrArg (·/(2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih]
    split <;> push_cast <;> ring

def offRate (i : ℕ) (s : Rim.Glyph) (x : Word) :=
  (8*lose i [s] x + (if s.1 then 0 else 16200):ℚ)/32400
def onRate (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :=
  (16200+2^i*(exits (i+1) p x:ℚ)+2^i*(lose (i+1) p x:ℚ)*u)/32400

theorem averageOff (i : ℕ) (s : Rim.Glyph) (x : Word) :
    avg (fun y => (if s.1 then (0:ℚ) else 1)/2 +
      (1/2)*(if clears i [s] x y then (1:ℚ) else 0)) = offRate i s x := by
  rw [avgLinear,hitsMean,offRate]
  split <;> ring

theorem averageOn (i : ℕ) (p : RimArithmetic.Pattern) (x : Word) (u : ℚ) :
    avg (fun y => (1:ℚ)/2 + 2^i/16*((depart (i+1) p x y:ℚ) +
      (if clears (i+1) p x y then (1:ℚ) else 0)*u)) = onRate i p x u := by
  rw [avgLinear,weightedMean,onRate]
  ring

#print axioms averageOn
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
