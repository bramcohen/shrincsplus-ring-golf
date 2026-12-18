import Uniform2754ChainRepairGapClamp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {A : Type} [Fintype A] [Nonempty A]
theorem disintegrate (p : A → A → A) (I : A → Prop)
    (invol : ∀ x y,p (p x y) (p y x)=x)
    (hold : ∀ x y,I (p x y) ↔ I x)
    (k : A → A) (f : A → ℚ)
    (lock : ∀ x y,I x → p x y=k y) :
    (avg fun x => Masks.ind (I x))*avg (fun x => f (k x)) =
      avg (fun x => Masks.ind (I x)*f x) := by
  let e : A × A ≃ A × A := {
    toFun := fun x => (p x.1 x.2,p x.2 x.1)
    invFun := fun x => (p x.1 x.2,p x.2 x.1)
    left_inv := fun x => Prod.ext (invol x.1 x.2) (invol x.2 x.1)
    right_inv := fun x => Prod.ext (invol x.1 x.2) (invol x.2 x.1) }
  have h := avgCongr e (fun v => Masks.ind (I v.1)*f v.1)
  rw [avgProd (A:=A) (B:=A),avgProd (A:=A) (B:=A)] at h
  simp only [avgConst,e,Equiv.coe_fn_symm_mk,hold] at h
  rw [h,←avgRight]
  refine congrArg avg (funext fun x => ?_)
  rw [←avgTimes]
  refine congrArg avg (funext fun y => ?_)
  by_cases u : I x
  · rw [lock x y u]
  simp [Masks.ind,u]

theorem indProd (I J : Prop) : Masks.ind (I ∧ J)=Masks.ind I*Masks.ind J := by
  unfold Masks.ind
  split_ifs <;> first | norm_num;done | tauto
#print axioms disintegrate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
