import Uniform2754LatePrefixInduction

/-! UNTESTED. Transport a nonnegative terminal payout through rational prefix
steps. A forward bound may use a different representation at each date,
for example a weighted sum of maxima over coarse classes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace Prefix
namespace Frame

/-- Apply directly to the fields of an exact frame proof. No rounded
integer layer or enumeration of all ticket assignments is required. -/
theorem rationalForwardBound {n j : ℕ} (k : Fin 3) (price : Price) (q : Tariff n j)
    (pay : State → ℚ) (payNN : ∀ s, 0 ≤ pay s)
    (valid : ℕ → Frame n j → Prop)
    (nn : ∀ b x y, 0 ≤ q b x y)
    (start : ∀ o S, valid 0 (first k o S))
    (done : ∀ u, valid (j+1) u → ∀ x y, u.P x → history u.H y →
      q u.prefixTrace x y ≤ u.factor * pay u.state)
    (advance : ∀ t ≤ j, ∀ u, valid t u → ∃ l : List (Frame n j),
      (∀ v ∈ l, valid (t+1) v) ∧
      (∀ x y b, 0 < q b x y → holds t u x y b → ∃ v ∈ l, holds (t+1) v x y b) ∧
      ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
        (l.map fun v => allowance v f).sum ≤
          allowance u (step price ⟨Event.width k,n,j⟩ t f))
    (V : ℕ → (State → ℚ) → ℚ)
    (initialBound : ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → root ⟨Event.width k,n,j⟩ f ≤ V 0 f)
    (push : ∀ t ≤ j, ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
      V t (step price ⟨Event.width k,n,j⟩ t f) ≤ V (t+1) f) :
    avg (fun x => avg (fun y => ∑ b, q b x y)) ≤ V (j+1) pay := by
  have layer : ∀ t ≤ j+1, ∃ f : State → ℚ, (∀ s, 0 ≤ f s) ∧
      (∀ u, valid t u → (node q t u).charge ≤ allowance u f) ∧
      V t f ≤ V (j+1) pay := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self =>
      exact ⟨pay, payNN, fun u h => finish q u pay (done u h), le_rfl⟩
    | of_succ t le ih =>
      obtain ⟨f,hf,cap,cost⟩ := ih
      have htj : t ≤ j := by omega
      refine ⟨step price ⟨Event.width k,n,j⟩ t f, step_nn _ _ _ _ hf, ?_,
        (push t htj f hf).trans cost⟩
      intro u hu
      obtain ⟨l,ok,hit,budget⟩ := advance t htj u hu
      refine (cover q t u l nn hit).trans (le_trans ?_ (budget f hf))
      rw [List.map_map]
      exact List.sum_le_sum fun v hv => cap v (ok v hv)
  obtain ⟨f,hf,cap,cost⟩ := layer 0 (Nat.zero_le _)
  refine le_trans (box_root k _ j f ?_) ((initialBound f hf).trans cost)
  intro o S
  have h := cap _ (start o S)
  rw [first_node] at h
  simpa only [Node.charge,rootNode,allowance,first,one_mul] using h

/-- Coarse classes can change between dates. Each mass is billed at an
upper envelope of the continuation on the corresponding class. -/
def coarseValue {α : Type} (G : Finset α) (m : α → ℚ)
    (E : α → (State → ℚ) → ℚ) (f : State → ℚ) : ℚ :=
  ∑ g ∈ G, m g * E g f

/-- The push premise of rationalForwardBound follows from one bound per
source class and one incoming mass check per destination class. -/
theorem coarseValue_push {α β : Type} (G : Finset α) (H : Finset β)
    (m : α → ℚ) (v : β → ℚ) (W : α → β → ℚ)
    (E : α → (State → ℚ) → ℚ) (F : β → (State → ℚ) → ℚ)
    (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (hm : ∀ g ∈ G, 0 ≤ m g) (hf : ∀ h ∈ H, 0 ≤ F h f)
    (localStep : ∀ g ∈ G, E g (step price r t f) ≤ ∑ h ∈ H, W g h * F h f)
    (incoming : ∀ h ∈ H, ∑ g ∈ G, m g * W g h ≤ v h) :
    coarseValue G m E (step price r t f) ≤ coarseValue H v F f := by
  unfold coarseValue
  calc
    _ ≤ ∑ g ∈ G, m g * (∑ h ∈ H, W g h * F h f) :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (localStep g hg) (hm g hg)
    _ = ∑ g ∈ G, ∑ h ∈ H, m g * W g h * F h f := by
      refine sum_congr rfl fun g _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun h _ => (mul_assoc _ _ _).symm
    _ = ∑ h ∈ H, ∑ g ∈ G, m g * W g h * F h f := sum_comm
    _ ≤ ∑ h ∈ H, v h * F h f := by
      refine sum_le_sum fun h hh => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (incoming h hh) (hf h hh)

/-- Total rational weight entering a class. Keep list multiplicities,
including repeated choices with identical targets. -/
def classWeight {β : Type} [DecidableEq β] (price : Price) (r : Row) (t : ℕ)
    (s : State) (classify : State → β) (h : β) : ℚ :=
  ((expand r t s).map fun d =>
    if classify (target r t (s.reset r t) d.1 d.2) = h then
      amount price r t (s.reset r t) d.1 d.2 else 0).sum

private theorem sum_by_destination {α β : Type} [DecidableEq β]
    (H : Finset β) (a : α → ℚ) (c : α → β) (v : β → ℚ)
    (l : List α) (inside : ∀ x ∈ l, c x ∈ H) :
    (l.map fun x => a x * v (c x)).sum =
      ∑ h ∈ H, (l.map fun x => if c x = h then a x else 0).sum * v h := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := inside x (by simp)
    have rest := ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [rest]
    congr 1
    rw [sum_eq_single_of_mem (c x) hx]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]

theorem step_le_classWeight {β : Type} [DecidableEq β]
    (H : Finset β) (price : Price) (r : Row) (t : ℕ) (s : State)
    (classify : State → β) (f : State → ℚ) (v W : β → ℚ)
    (hv : ∀ h ∈ H, 0 ≤ v h)
    (coverNext : ∀ d ∈ expand r t s,
      let y := target r t (s.reset r t) d.1 d.2
      classify y ∈ H ∧ f y ≤ v (classify y))
    (bound : ∀ h ∈ H, classWeight price r t s classify h ≤ W h) :
    step price r t f s ≤ ∑ h ∈ H, W h * v h := by
  let y := fun d : Transition => target r t (s.reset r t) d.1 d.2
  let a := fun d : Transition => amount price r t (s.reset r t) d.1 d.2
  let c := fun d : Transition => classify (y d)
  unfold step
  refine le_trans ?_ (sum_le_sum (s := H) fun h hh =>
    mul_le_mul_of_nonneg_right (bound h hh) (hv h hh))
  refine le_trans ?_ (sum_by_destination H a c v (expand r t s)
    (fun d hd => (coverNext d hd).1)).le
  exact List.sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_left (coverNext d hd).2 (amount_nn _ _ _ _ _ _)

/-- Rational mass of the initial centre counts mapped to one class. -/
def initialClassWeight {β : Type} [DecidableEq β] (r : Row)
    (classify : State → β) (h : β) : ℚ :=
  ((List.range (r.lanes+1)).map fun k =>
    if classify ⟨k,k,false,0,0,{}⟩ = h then
      (r.lanes.choose k : ℚ) * ((r.width-1 : ℕ) : ℚ)^(r.lanes-k) / (r.width : ℚ)^r.lanes
    else 0).sum

theorem root_le_coarseValue {β : Type} [DecidableEq β] (H : Finset β)
    (r : Row) (classify : State → β) (f : State → ℚ) (m : β → ℚ)
    (E : β → (State → ℚ) → ℚ)
    (he : ∀ h ∈ H, 0 ≤ E h f)
    (coverStart : ∀ k ≤ r.lanes,
      let s : State := ⟨k,k,false,0,0,{}⟩
      classify s ∈ H ∧ f s ≤ E (classify s) f)
    (bound : ∀ h ∈ H, initialClassWeight r classify h ≤ m h) :
    root r f ≤ coarseValue H m E f := by
  let s := fun k : ℕ => (⟨k,k,false,0,0,{}⟩ : State)
  let a := fun k : ℕ =>
    (r.lanes.choose k : ℚ) * ((r.width-1 : ℕ) : ℚ)^(r.lanes-k) / (r.width : ℚ)^r.lanes
  let c := fun k => classify (s k)
  have hk : ∀ k ∈ List.range (r.lanes+1), k ≤ r.lanes :=
    fun k h => Nat.le_of_lt_succ (List.mem_range.mp h)
  unfold root coarseValue
  refine le_trans ?_ (sum_le_sum (s := H) fun h hh =>
    mul_le_mul_of_nonneg_right (bound h hh) (he h hh))
  refine le_trans ?_ (sum_by_destination H a c (fun h => E h f) (List.range (r.lanes+1))
    (fun k h => (coverStart k (hk k h)).1)).le
  have ha : ∀ k, 0 ≤ a k := by
    intro k
    unfold a
    positivity
  exact List.sum_le_sum fun k h => mul_le_mul_of_nonneg_left (coverStart k (hk k h)).2 (ha k)

/-- A finite cover of a class is a proof witness. The numerical check
does not need to evaluate the maximum on its individual members. -/
def envelope (xs : List State) (f : State → ℚ) : ℚ :=
  xs.foldr (fun s b => max (f s) b) 0

theorem envelope_le (xs : List State) (f : State → ℚ) (b : ℚ) (hb : 0 ≤ b)
    (all : ∀ s ∈ xs, f s ≤ b) : envelope xs f ≤ b := by
  induction xs with
  | nil => exact hb
  | cons s xs ih =>
    exact max_le (all s (by simp)) (ih fun y h => all y (List.mem_cons_of_mem _ h))

theorem envelope_nn (xs : List State) (f : State → ℚ) : 0 ≤ envelope xs f := by
  induction xs with
  | nil => exact le_rfl
  | cons s xs ih => exact ih.trans (le_max_right (f s) _)

theorem le_envelope {s : State} {xs : List State} (h : s ∈ xs) (f : State → ℚ) :
    f s ≤ envelope xs f := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · exact le_max_left _ (envelope xs f)
    · exact (ih hs).trans (le_max_right (f x) _)

/-- Turn a row of class-weight bounds into the local premise of coarseValue_push. -/
theorem envelope_step {β : Type} [DecidableEq β] (H : Finset β)
    (price : Price) (r : Row) (t : ℕ) (xs : List State) (ys : β → List State)
    (classify : State → β) (f : State → ℚ) (W : β → ℚ)
    (hw : ∀ h ∈ H, 0 ≤ W h)
    (covered : ∀ s ∈ xs, ∀ d ∈ expand r t s,
      let y := target r t (s.reset r t) d.1 d.2
      classify y ∈ H ∧ y ∈ ys (classify y))
    (bound : ∀ s ∈ xs, ∀ h ∈ H, classWeight price r t s classify h ≤ W h) :
    envelope xs (step price r t f) ≤ ∑ h ∈ H, W h * envelope (ys h) f := by
  refine envelope_le _ _ _ (sum_nonneg fun h hh => mul_nonneg (hw h hh) (envelope_nn _ _)) ?_
  intro s hs
  refine step_le_classWeight H price r t s classify f (fun h => envelope (ys h) f) W
    (fun _ _ => envelope_nn _ _) ?_ (bound s hs)
  intro d hd
  exact ⟨(covered s hs d hd).1, le_envelope (covered s hs d hd).2 f⟩

#print axioms envelope_step

#print axioms root_le_coarseValue

#print axioms step_le_classWeight

#print axioms coarseValue_push

#print axioms rationalForwardBound
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
