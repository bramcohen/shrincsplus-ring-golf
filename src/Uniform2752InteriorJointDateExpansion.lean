import Uniform2752InteriorJointBracket

/-! JointDateExpansion2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
open Uniform2752InteriorBandCore.Exact (MaskIn choicesObs repeatObs forced tableObs)
variable {I : Type} [Fintype I]

theorem avgSumObs {Y : Type} [Fintype Y] (f : I → Y → ℚ) :
    avg (fun y => ∑ i, f i y) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm,sum_div]

def distributes (P : Obs) : Prop :=
  ∀ {J : Type} [Fintype J] (f : J → Atom → ℚ), P (fun x => ∑ i, f i x) = ∑ i, P (f i)

theorem digitDistributes (b : ℕ) (t : Fin (radix b)) (r : ℕ) :
    distributes (digitObs b t r) := by
  intro J inst f
  unfold digitObs
  simp_rw [show ∀ y, avg (fun z => ∑ i, f i (rankAtom b t y r z)) =
    ∑ i, avg (fun z => f i (rankAtom b t y r z)) from
      fun y => avgSumObs (fun i z => f i (rankAtom b t y r z))]
  exact avgSumObs (fun i y => avg fun z => f i (rankAtom b t y r z))

abbrev AllowedDay (M : MaskIn) := {j : Fin 4 // M.support.testBit j.val = true}

theorem enabledSum (M : MaskIn) (P : ℕ → Obs) (F : Atom → ℚ) :
    choicesObs M P (List.range 4) (fun _ => 0) F =
      ∑ j : AllowedDay M, P (j.val.val+1) F := by
  let f := fun j : Fin 4 => if M.support.testBit j.val then P (j.val+1) F else 0
  have e : ∑ j, f j = ∑ j : AllowedDay M, P (j.val.val+1) F := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin 4 => M.support.testBit j.val = true) f]
    have z : (∑ j : {i : Fin 4 // ¬ M.support.testBit i.val = true}, f j.val) = 0 :=
      sum_eq_zero fun j _ => if_neg j.property
    rw [z,add_zero]
    exact sum_congr rfl fun j _ => if_pos j.property
  rw [← e,Fin.sum_univ_four]
  rw [show List.range 4 = [0,1,2,3] by decide]
  simp only [choicesObs,List.foldl_cons,List.foldl_nil,f,
    show (0 : Fin 4).val = 0 from rfl,show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl]
  split_ifs <;> simp [add_assoc]

theorem dateExpansion (P : I → Obs) (lin : ∀ i, distributes (P i)) (m : ℕ) (F : Atom → ℚ) :
    repeatObs (fun G => ∑ i, P i G) m F =
      ∑ d : Fin m → I, nestedObs P (List.ofFn d) F := by
  induction m generalizing F with
  | zero => simp [repeatObs,nestedObs]
  | succ m ih =>
    rw [← repeatFront,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => I)),
      Fintype.sum_prod_type]
    unfold pairObs
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,
      Fin.cons_zero,Fin.cons_succ]
    simp_rw [ih]
    exact lin i (fun (d : Fin m → I) x => nestedObs P (List.ofFn d) (fun y => F (combine x y)))

#print axioms avgSumObs
#print axioms digitDistributes
#print axioms enabledSum
#print axioms dateExpansion
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
