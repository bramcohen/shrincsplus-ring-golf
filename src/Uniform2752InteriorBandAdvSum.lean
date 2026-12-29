import Uniform2752InteriorBandEntryFit

/-! Expand the executable rational row by destination. Repeated
entries add in each of the six components. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def component (mark : Bool) (v : ℚ × ℚ) := if mark then v.2 else v.1

def result (mark : Bool) (l r : ℚ × ℚ) (a : Bool → Allowance) :=
  (a false).eval (component mark l) (component mark r) + (a true).eval l.1 r.1

theorem result_add (mark : Bool) (l r : ℚ × ℚ) (a b : Bool → Allowance) :
    result mark l r (fun m => plus (a m) (b m)) =
      result mark l r a + result mark l r b := by
  unfold result plus Allowance.eval
  ring

theorem result_one (den : ℕ) (mark : Bool) (L R : QVec) (e : Entry) :
    result mark (qat L e.h) (qat R e.h) (fun m => rates den m e) =
      component mark (contribution L R e) / den := by
  cases mark <;> simp [result,component,contribution,rates,Allowance.eval] <;> ring

def output (den : ℕ) (mark : Bool) (L R : QVec) (es : List Entry) (h : ℕ) :=
  result mark (qat L h) (qat R h) (fun m => fees den h m es)

theorem output_cons (den : ℕ) (mark : Bool) (L R : QVec) (es : List Entry) (e : Entry) (h : ℕ) :
    output den mark L R (e::es) h =
      (if h = e.h then component mark (contribution L R e) / den else 0) +
      output den mark L R es h := by
  by_cases eq : h = e.h
  · subst h
    simp only [output,fees,if_true]
    rw [result_add _ _ _ (fun m => rates den m e) (fun m => fees den e.h m es),result_one]
  simp [output,fees,eq]

theorem adv_sum (den : ℕ) (mark : Bool) (L R : QVec) (es : List Entry)
    (H : Finset ℕ) (rows : ∀ e ∈ es, e.h ∈ H) :
    ∑ h ∈ H, output den mark L R es h = component mark (qadvRow L R es) / den := by
  induction es with
  | nil => simp [qadvRow,component,output,result,fees,Allowance.eval]
  | cons e es ih =>
    simp_rw [output_cons]
    rw [sum_add_distrib,sum_ite_eq' H e.h,if_pos (rows e (by simp)),
      ih (fun x hx => rows x (by simp [hx])),adv_cons]
    cases mark <;> simp [component,addPair,add_div]

#print axioms adv_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
