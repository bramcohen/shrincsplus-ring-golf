import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 9500

theorem avgTimes {A : Type} [Fintype A] (c : ℚ) (f : A → ℚ) :
    avg (fun a => c * f a) = c * avg f := by
  unfold avg
  rw [←mul_sum,mul_div_assoc]
theorem payScale {m d c : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (l : List Lanes.Frame) (i : ℕ) :
    Lanes.pay m d c l i = c * Lanes.pay m (c*d) 1 l i := by
  unfold Lanes.pay
  rw [one_mul]
  split
  · ring
  have z : 0 ≤ d * Lanes.factor i * 2 ^ Lanes.cost l := by unfold Lanes.factor;positivity
  rcases hc.eq_or_lt with e|e
  · subst c
    simp [quote,keep,hm]
  rw [quoteScale hm z (Lanes.massPos l) e]
  ring_nf
theorem payMono {m d e : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (le : d ≤ e)
    (l : List Lanes.Frame) (i : ℕ) : Lanes.pay m d 1 l i ≤ Lanes.pay m e 1 l i := by
  unfold Lanes.pay
  rw [one_mul]
  split
  · exact le_rfl
  exact quoteMono hm (by unfold Lanes.factor;positivity) (Lanes.massPos l) le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
      (by unfold Lanes.factor;positivity)) (by positivity))

variable {H X : Type} [Fintype H] [DecidableEq H]
  (p : X → Path) (v : Word44)
def unitTerms (c : ℚ) (hc : 0 ≤ c) (a : H → X) : Terms :=
  let t := terms p v c hc a
  ⟨t.m,c*t.d,1,t.hm,mul_nonneg hc t.hd,by decide⟩
theorem valueScale (c : ℚ) (hc : 0 ≤ c) (a : H → X) (b i : ℕ) :
    value p v (terms p v c hc) a b i = c * value p v (unitTerms p v c hc) a b i := by
  unfold value balance score
  rw [←avgTimes]
  apply congrArg avg
  funext y
  exact payScale (terms p v c hc a).hm (terms p v c hc a).hd hc _ _
theorem valueUp {c e : ℚ} (hc : 0 ≤ c) (he : 0 ≤ e) (le : c ≤ e) (a : H → X) (b i : ℕ) :
    value p v (unitTerms p v c hc) a b i ≤ value p v (unitTerms p v e he) a b i := by
  apply avgMono
  intro y
  have d := (terms p v c hc a).hd
  exact payMono (terms p v c hc a).hm (mul_nonneg hc d)
    (mul_le_mul_of_nonneg_right le d) _ _
#print axioms valueScale
#print axioms valueUp
end
end Short2755.Primary.RootGame.Alias29.Reentry
