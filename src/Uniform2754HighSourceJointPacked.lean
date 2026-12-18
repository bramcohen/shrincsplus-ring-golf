import Uniform2754HighSourceJointRows
import Uniform2754HighSourceJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

def shifted (P : Grid) (x : Grant) (f d : ℕ) (z : Weights) :=
  term P x (f+z.1+z.2.1) (d+z.2.2) z.1 z.2.1 z.2.2

def priceAt (P : Grid) (x : Grant) (lag r f d : ℕ) :=
  Return.contract lag r (shifted P x f d)

theorem byStops {f : FrameOf} {k : Fin 3} {t lag : ℕ} (r a d : ℕ) (P : Grid) (x : Grant)
    (c : ∀ s e, Choices s f k t lag e)
    (h : ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ r=0) →
      (c s e).remaining ≤ shifted P x a d e) :
    (∑ e ∈ Joint.terms.toFinset, collect r (fun s => (c s e).actual)) ≤ priceAt P x lag r a d :=
  completeRows r (shifted P x a d) c h

theorem priceMono {P G : Grid} (x : Grant) (valid : x.ok) (lag r f d : ℕ)
    (le : ∀ h y i j, i+j ≤ 4 → P h y i j ≤ G h y i j) :
    priceAt P x lag r f d ≤ priceAt G x lag r f d := by
  unfold priceAt Return.contract
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro z m
  have u := (by decide : ∀ a ∈ Joint.terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  obtain ⟨a,b,c,e⟩ := valid
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold shifted term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) a)
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) b))
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) c))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) e)
      (by positivity))

theorem rescale (a : ℚ) (P : Grid) (x : Grant) (lag r f d : ℕ) :
    priceAt (Joint.scale a P) x lag r f d = a * priceAt P x lag r f d := by
  unfold priceAt Return.contract
  rw [←mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro z _
  unfold shifted term Joint.scale
  ring
theorem degreeBound (s : Joint.Stream) (ok : ∀ h d, Joint.fits (s h d) h)
    (x : Grant) (u : x.ok) (lag r f d : ℕ) :
    priceAt (Joint.packed s) x lag r f d ≤ priceAt (degreeThree (Joint.packed s)) x lag r f d := by
  apply priceMono x u lag r f d
  intro h y i j _
  unfold degreeThree
  split
  · exact le_rfl
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ b => simpa [Joint.packed] using (gridStep (ok h y) 0 b).2
  | succ a =>
    cases j with
    | zero => simpa [Joint.packed] using (gridStep (ok h y) a 0).1
    | succ b => exact Joint.compress (ok h y) a b

#print axioms byStops
#print axioms priceMono
#print axioms degreeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
