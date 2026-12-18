import Uniform2754HighSourceAxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000

variable {A : Type} [Fintype A] [DecidableEq A] (X : A → Type)
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)]

theorem oneIndependent (i : A) (v : ((a : A) → X a) → ℚ) (f : X i → ℚ)
    (same : ∀ p a,v (Function.update p i a)=v p) :
    avg (fun p => v p * f (p i)) = avg v * avg f := by
  have e := avgCongr (swapFirst X i) (fun z => v z.2 * f (z.2 i))
  rw [avgProd,avgProd] at e
  simp only [swapFirst,Equiv.coe_fn_symm_mk,Function.update_self,same,avgConst] at e
  have q (a : X i) : avg (fun p => v p*f a)=avg v*f a := by
    unfold avg
    rw [←sum_mul,div_mul_eq_mul_div]
  simp_rw [q] at e
  refine e.trans ?_
  unfold avg
  rw [←mul_sum,mul_div_assoc]

theorem twoIndependent (i j : A) (ne : i≠j)
    (v : ((a : A) → X a) → ℚ) (f : X i → X j → ℚ)
    (one : ∀ p a,v (Function.update p i a)=v p)
    (two : ∀ p a,v (Function.update p j a)=v p) :
    avg (fun p => v p * f (p i) (p j)) = avg v * avg (fun a => avg (f a)) := by
  have e := avgCongr (swapFirst X i) (fun z => v z.2 * f (z.2 i) (z.2 j))
  rw [avgProd,avgProd] at e
  simp only [swapFirst,Equiv.coe_fn_symm_mk,Function.update_self,
    Function.update_of_ne ne.symm,one,avgConst] at e
  simp_rw [fun a => oneIndependent X j v (f a) two] at e
  refine e.trans ?_
  unfold avg
  rw [←mul_sum,mul_div_assoc]

theorem twoMean (i j : A) (ne : i≠j) (f : X i → X j → ℚ) :
    avg (fun p : (a : A) → X a => f (p i) (p j)) = avg (fun a => avg (f a)) := by
  simpa only [avgConst,one_mul] using twoIndependent X i j ne (fun _ => 1) f
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem wordMean (i j : Fin 11) (ne : i≠j)
    (f : Fin (radix i.val) → Fin (radix j.val) → ℚ) :
    avg (fun p : Vector11 => f (p i) (p j)) = avg (fun a => avg (f a)) := by
  letI : ∀ a : Fin 11, Nonempty (Fin (radix a.val)) :=
    fun a => ⟨⟨0,(Paths.limits a.val).1⟩⟩
  exact twoMean (fun a : Fin 11 => Fin (radix a.val)) i j ne f

#print axioms wordMean
#print axioms twoIndependent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
