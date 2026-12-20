import Uniform2754CarrierThirdBand
import Uniform2754CarrierThirdMoment
import Uniform2754CarrierWordShape

/-! Collect all requested demand bands and extract the coefficient
of the actual physical moment sum from the rational grid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative
open _root_.Uniform2754.CarrierThird _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2000000

def bands (h lo hi : ℕ) :=
  (List.range (h+1)).filter fun p => decide (lo ≤ h-p ∧ h-p ≤ hi)

def bill (L k h lo hi : ℕ) (rows : ℕ → List ThirdMenu) (Z : ℕ → Finset Census) :=
  ((bands h lo hi).map fun p =>
    ((rows p).map (menuCost scalar A B S D (Z p) L k)).sum).sum

theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → BiQ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem range_sum (n : ℕ) (f : ℕ → BiQ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

variable {L k h lo hi : ℕ} {rows : ℕ → List ThirdMenu} {Z : ℕ → Finset Census}

theorem formal_bill (le : h ≤ L)
    (hz : ∀ p ∈ bands h lo hi, ∀ z, z ∈ Z p ↔ slice (band k p (h-p)) z)
    (ok : ∀ p ∈ bands h lo hi, ∀ r ∈ rows p, admissibleMenu k p r) :
    formalGrid L h lo hi rows = bill L k h lo hi rows Z := by
  unfold formalGrid domain bill bands
  rw [flat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [flat_sum,range_sum,List.map_map,Function.comp_apply]
  exact row_cost scalar A B S D (rows p) L k (h-p) (by omega) (Z p) p (hz p hp) (ok p hp)

theorem bill_bound (le : h ≤ L)
    (hz : ∀ p ∈ bands h lo hi, ∀ z, z ∈ Z p ↔ slice (band k p (h-p)) z)
    (ok : ∀ p ∈ bands h lo hi, ∀ r ∈ rows p, admissibleMenu k p r)
    (s t : ℕ) (cap : ℚ) (paid : grid L h lo hi rows s t / (3^h * 2^816) ≤ cap) :
    (((bill L k h lo hi rows Z).coeff t).coeff s) / 2^816 ≤ cap := by
  rw [← formal_grid,formal_bill le hz ok,mul_comm _ ((3:ℚ)^h),
    mul_div_mul_left _ _ (by positivity : (3:ℚ)^h ≠ 0)] at paid
  exact paid

def ranked (r : ThirdMenu) : Ranked := ⟨r.menu,r.weights,fun _ => []⟩

def validRows (n k h lo hi : ℕ) (rows : ℕ → List ThirdMenu) :=
  (bands h lo hi).all fun p => ((rows p).map ranked).all (shaped n k (k+p))

theorem valid_rows {n : ℕ} (shape : validRows n k h lo hi rows = true)
    (p : ℕ) (hp : p ∈ bands h lo hi) (r : ThirdMenu) (hr : r ∈ rows p) :
    admissibleMenu k p r := by
  have row := List.all_eq_true.mp shape p hp
  obtain ⟨hk,hp',len,ok⟩ := shaped_ok row (ranked r) (List.mem_map_of_mem hr)
  change k ≤ r.a at hk
  change k+p = r.a+r.menu.input.e at hp'
  exact ⟨hk,by omega,len,fun ws hw => (ok ws hw).1⟩

def targets (k h p : ℕ) : Finset Census :=
  let M := h-p
  ((List.range (M+1)).flatMap fun b =>
    (List.range (M-b+1)).map fun c => Census.mk k p b c (M-b-c)).toFinset

theorem mem_targets (k h p : ℕ) (z : Census) :
    z ∈ targets k h p ↔ slice (band k p (h-p)) z := by
  obtain ⟨i,a,b,c,d⟩ := z
  simp only [targets,List.mem_toFinset,List.mem_flatMap,List.mem_range,List.mem_map,
    Census.mk.injEq,slice,band]
  constructor
  · rintro ⟨u,hu,v,hv,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,by omega⟩
  · rintro ⟨rfl,rfl,eq⟩
    exact ⟨b,by omega,c,by omega,rfl,rfl,rfl,rfl,by omega⟩

theorem targets_bound {n : ℕ} (le : h ≤ L) (shape : validRows n k h lo hi rows = true)
    (s t : ℕ) (cap : ℚ) (paid : grid L h lo hi rows s t / (3^h * 2^816) ≤ cap) :
    (((bill L k h lo hi rows (targets k h)).coeff t).coeff s) / 2^816 ≤ cap :=
  bill_bound le (fun p _ => mem_targets k h p) (valid_rows shape) s t cap paid

#print axioms targets_bound
#print axioms valid_rows
#print axioms bill_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
