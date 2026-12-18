import Uniform2754CallsPrior

/-! Eliminate the auxiliary completion coordinates from the expectation.
Every input, weight, count and outcome below lives on the packet table. -/
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 360000

abbrev Table := Packet → Ans
def packets (h : Draw) : Table := h ∘ physical

theorem packets_law : Fair packets := Fair.restrict physical

variable {A B : Type} {w v : Width} {p q : Place}

def Unread (w : Width) (p : Place) (f : Table → A) : Prop :=
  ∀ a b, (∀ k, ¬ searchAt w p (physical k) → a k = b k) → f a = f b

theorem Unread.outside {f : Table → A} (h : Unread w p f) :
    Outside w p (f ∘ packets) :=
  fun _ _ => h _ _ fun _ hk => if_neg hk

theorem Unread.bind {f : Table → A} (h : Unread w p f)
    {g : A → Table → B} (hg : ∀ x, Unread w p (g x)) :
    Unread w p (fun t => g (f t) t) := by
  intro a b e
  change g (f a) a = g (f b) b
  rw [h a b e]
  exact hg _ a b e

theorem Unread.read (ne : p ≠ q) {f : Table → A}
    (hf : ∀ a b, (∀ k, searchAt v q (physical k) → a k = b k) → f a = f b) :
    Unread w p f :=
  fun a b e => hf a b fun k hk => e k fun u => fresh_positions ne _ u hk

variable {x : Table → Bases} {r : Table → Request} {mass : Table → ℝ}
    {visit : Table → Visit w} {fail : Table → Bool}

structure Physical (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request)
    (mass : Table → ℝ) (visit : Table → Visit w) (fail : Table → Bool) : Prop where
  nonneg : ∀ a, 0 ≤ mass a
  stable : Unread w p mass
  base : Unread w p x
  request : Unread w p r
  work : ∀ h, mass (packets h) ≠ 0 → ¬ exception w p (x (packets h)) h →
    (visit (packets h)).work ≤ (examined w p (x (packets h)) (r (packets h)) h).work
  loss : ∀ h, mass (packets h) ≠ 0 → ¬ exception w p (x (packets h)) h →
    fail (packets h) → rejected w p (x (packets h)) (r (packets h)) h

theorem Physical.history (c : Physical w p x r mass visit fail) :
    History w p (x ∘ packets) (r ∘ packets) (mass ∘ packets) (visit ∘ packets) (fail ∘ packets) :=
  ⟨fun h => c.nonneg (packets h),c.stable.outside,c.base.outside,c.request.outside,c.work,c.loss⟩

theorem Physical.charge (c : Physical w p x r mass visit fail) (extra : Table → ℕ)
    (he : ∀ t, mass t ≠ 0 → extra t ≤ Signing.reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (visit t) (extra t) (fail t) s u) ≤
      (𝔼 t, mass t) * ((Signing.z w.row * Signing.fresh u : ℚ) : ℝ) := by
  rw [← packets_law (fun t => mass t * payment (visit t) (extra t) (fail t) s u),
    ← packets_law mass]
  exact c.history.charge (extra ∘ packets) (fun h => he (packets h)) hs hc hu

#print axioms Unread.bind
#print axioms Unread.read
#print axioms Physical.charge
end
end Uniform2754.Calls.Wire
