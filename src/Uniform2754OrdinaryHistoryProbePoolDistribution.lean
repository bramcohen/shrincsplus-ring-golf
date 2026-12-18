import Uniform2754OrdinaryHistoryProbePoolSide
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
