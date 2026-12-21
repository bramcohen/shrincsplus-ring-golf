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

#print axioms coarseValue_push

#print axioms rationalForwardBound
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
