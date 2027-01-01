import Uniform2752RetainedContact

/-! RetainedContact2752 §9. A transition is split by the arrival
count or any refinement of it. Test the exit cap before summation.
Both lanes use the same test and the same enhanced path prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Paths
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Step (S A : Type) where
  x : S → S → A → ℚ
  y : S → S → A → ℚ
  x0 : ∀ i j a, 0 ≤ x i j a
  y0 : ∀ i j a, 0 ≤ y i j a
  keep : Bool → S → S → A → Prop
  nested : ∀ i j a, keep false i j a → keep true i j a

variable {S A : Type} [Fintype S] [Fintype A]

def matrix (b : Bool) (t : Step S A) : Kernel S where
  X i j := ∑ a, if t.keep b i j a then t.x i j a else 0
  Y i j := ∑ a, if t.keep b i j a then t.y i j a else 0
  x0 i j := sum_nonneg fun a _ => by split; exacts [t.x0 i j a,le_rfl]
  y0 i j := sum_nonneg fun a _ => by split; exacts [t.y0 i j a,le_rfl]

abbrev Route (ts : List (Step S A)) := Fin ts.length → S × A

def accepts (b : Bool) : (ts : List (Step S A)) → S → Route ts → Prop
  | [], _, _ => True
  | t::ts, i, p => t.keep b i (p 0).1 (p 0).2 ∧
      accepts b ts (p 0).1 (fun j => p j.succ)

def amount (w : PairVec S) : (ts : List (Step S A)) → S → Route ts → ℚ × ℚ
  | [], i, _ => (w.1 i,w.2 i)
  | t::ts, i, p =>
    let v := amount w ts (p 0).1 (fun j => p j.succ)
    let x := t.x i (p 0).1 (p 0).2
    (x*v.1,x*v.2+t.y i (p 0).1 (p 0).2*v.1)

omit [Fintype S] [Fintype A] in
theorem nested (ts : List (Step S A)) (i : S) (p : Route ts) :
    accepts false ts i p → accepts true ts i p := by
  induction ts generalizing i with
  | nil => exact id
  | cons t ts ih =>
    rw [accepts,accepts]
    exact fun h => ⟨t.nested _ _ _ h.1,ih _ _ h.2⟩

omit [Fintype S] [Fintype A] in
theorem amount_nn (w : PairVec S) (hw : 0 ≤ w) (ts : List (Step S A)) (i : S)
    (p : Route ts) : 0 ≤ amount w ts i p := by
  induction ts generalizing i with
  | nil => exact ⟨hw.1 i,hw.2 i⟩
  | cons t ts ih =>
    rw [amount]
    have h := ih (p 0).1 (fun j => p j.succ)
    exact ⟨mul_nonneg (t.x0 _ _ _) h.1,add_nonneg (mul_nonneg (t.x0 _ _ _) h.2)
      (mul_nonneg (t.y0 _ _ _) h.1)⟩

theorem split_route (ts : List (Step S A)) (t : Step S A) (f : Route (t::ts) → ℚ) :
    ∑ p, f p = ∑ j, ∑ a, ∑ p : Route ts, f (Fin.cons (j,a) p) := by
  let e := Fin.consEquiv (fun _ : Fin (ts.length+1) => S × A)
  calc
    _ = ∑ q : (S × A) × Route ts, f (e q) :=
      (Fintype.sum_equiv e (fun q => f (e q)) f (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type,Fintype.sum_prod_type]; rfl

def collect (b : Bool) (w : PairVec S) (ts : List (Step S A)) (i : S)
    (f : ℚ × ℚ → ℚ) : ℚ :=
  ∑ p : Route ts, if accepts b ts i p then f (amount w ts i p) else 0

theorem plain (b : Bool) (w : PairVec S) (ts : List (Step S A)) (i : S) :
    collect b w ts i Prod.fst = (backward (ts.map (matrix b)) w).1 i := by
  induction ts generalizing i with
  | nil => simp [collect,Route,accepts,amount,backward]
  | cons t ts ih =>
    change collect b w (t::ts) i Prod.fst =
      ∑ j, (matrix b t).X i j * (backward (ts.map (matrix b)) w).1 j
    simp_rw [← ih]
    unfold collect
    rw [split_route]
    simp only [matrix,sum_mul,mul_sum,accepts,amount,Fin.cons_zero,Fin.cons_succ]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
    by_cases h : t.keep b i j a <;> by_cases g : accepts b ts j p <;> simp [h,g]

theorem changed (b : Bool) (w : PairVec S) (ts : List (Step S A)) (i : S) :
    collect b w ts i Prod.snd = (backward (ts.map (matrix b)) w).2 i := by
  induction ts generalizing i with
  | nil => simp [collect,Route,accepts,amount,backward]
  | cons t ts ih =>
    change collect b w (t::ts) i Prod.snd =
      (∑ j, (matrix b t).X i j * (backward (ts.map (matrix b)) w).2 j) +
      ∑ j, (matrix b t).Y i j * (backward (ts.map (matrix b)) w).1 j
    simp_rw [← ih,← plain]
    unfold collect
    rw [split_route]
    simp only [matrix,sum_mul,mul_sum,accepts,amount,Fin.cons_zero,Fin.cons_succ,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
    by_cases h : t.keep b i j a <;> by_cases g : accepts b ts j p <;> simp [h,g]

abbrev Full (ts : List (Step S A)) := S × Route ts

def cost (v w : PairVec S) (ts : List (Step S A)) (p : Full ts) :=
  v.1 p.1 * (amount w ts p.1 p.2).2 + v.2 p.1 * (amount w ts p.1 p.2).1

def total (b : Bool) (v w : PairVec S) (ts : List (Step S A)) :=
  pairCost v (backward (ts.map (matrix b)) w)

def selected (ts : List (Step S A)) (p : Full ts) :=
  accepts true ts p.1 p.2 ∧ ¬ accepts false ts p.1 p.2

theorem expand (b : Bool) (v w : PairVec S) (ts : List (Step S A)) :
    total b v w ts = ∑ p : Full ts, if accepts b ts p.1 p.2 then cost v w ts p else 0 := by
  rw [total,pairCost,dot,dot,← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← changed,← plain,collect,collect,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : accepts b ts i p <;> simp [h,cost]

theorem difference (v w : PairVec S) (ts : List (Step S A)) :
    total true v w ts - total false v w ts =
      ∑ p : Full ts, if selected ts p then cost v w ts p else 0 := by
  rw [expand,expand,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : accepts false ts p.1 p.2
  · simp [h,nested ts p.1 p.2 h,selected]
  · simp [h,selected]

variable {I : Type} [Fintype I]

theorem preimages (v w : PairVec S) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ts : List (Step S A)) (route : I → Full ts) (f : I → ℚ)
    (valid : ∀ i, selected ts (route i))
    (localCost : ∀ p ∈ univ.image route, ∑ i with route i = p, f i ≤ cost v w ts p) :
    ∑ i, f i ≤ total true v w ts - total false v w ts := by
  rw [difference,← sum_fiberwise_of_maps_to (fun i _ => mem_univ (route i))]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p ∈ univ.image route
  · obtain ⟨i,_,e⟩ := mem_image.mp h
    rw [if_pos (e ▸ valid i)]
    exact localCost p h
  · have emp : (univ.filter fun i => route i = p) = ∅ := by
      simp only [filter_eq_empty_iff]
      exact fun i hi e => h (mem_image.mpr ⟨i,hi,e⟩)
    rw [emp,sum_empty]
    split
    · have nn := amount_nn w hw ts p.1 p.2
      exact add_nonneg (mul_nonneg (hv.1 _) nn.2) (mul_nonneg (hv.2 _) nn.1)
    · exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Paths
