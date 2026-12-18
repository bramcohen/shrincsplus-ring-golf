import Uniform2754OrdinaryHistoryProbePoolAlphabet
import Uniform2754HighSourceOrbitAxes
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


open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754

theorem pairLast (f : RimArithmetic.Word → RimArithmetic.Word → ℚ) :
    Reentry.avg (fun p : Vector11 => f (four (Paths.ordinary p) 36) (four (Paths.ordinary p) 40)) =
      avg (fun x => avg (f x)) := by
  let F : Fin 2025 → Fin 2025 → ℚ := fun x y => f (digitsLast x.val) (digitsLast y.val)
  change Reentry.avg (fun p : Vector11 => F (p 9) (p 10)) = _
  refine (HighSource.wordMean 9 10 (by decide) F).trans ?_
  change Reentry.avg (fun x : Fin 2025 => Reentry.avg (F x)) = _
  simp only [Reentry.avg,Fintype.card_fin,Nat.cast_ofNat,F]
  simp_rw [uniformLast]
  exact uniformLast (fun x => avg (f x))

theorem vectorLaw (rho : Ranks Vector11) (g : rho.helper = Paths.ordinary) :
    helperLaw (fun _ => 1 / (Fintype.card Vector11:ℚ)) rho := by
  intro f
  rw [g,←pairLast,←mul_sum,one_div,inv_mul_eq_div]
  rfl

theorem weightedLaw (v : Vector11 → ℚ) (rho : Ranks Vector11) (g : rho.helper = Paths.ordinary)
    (one : ∑ p,v p = 1)
    (left : ∀ p a,v (Function.update p 9 a)=v p)
    (right : ∀ p a,v (Function.update p 10 a)=v p) :
    helperLaw v rho := by
  intro f
  let _ : ∀ a : Fin 11, Nonempty (Fin (radix a.val)) :=
    fun a => ⟨⟨0,(Paths.limits a.val).1⟩⟩
  let F : Fin 2025 → Fin 2025 → ℚ := fun x y => f (digitsLast x.val) (digitsLast y.val)
  have e := HighSource.twoIndependent (fun a : Fin 11 => Fin (radix a.val)) 9 10
      (by decide) v F left right
  rw [←HighSource.wordMean 9 10 (by decide) F] at e
  rw [g,←pairLast]
  change (∑ p : Vector11,v p * F (p 9) (p 10)) =
    Reentry.avg (fun p : Vector11 => F (p 9) (p 10))
  unfold Reentry.avg at e ⊢
  rw [one,one_div,inv_mul_eq_div] at e
  have nz : (Fintype.card Vector11:ℚ) ≠ 0 := by positivity
  exact (div_left_inj' nz).mp e

#print axioms vectorLaw
#print axioms weightedLaw
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
