import Uniform2754HighSourceOrderedEventOrdMarkerTarget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ) (q m c : ℕ)

def freeSlots := if p = none then c + (q-max c m) else q-m

def amount (v : ℕ → ℚ) : Value := fun x n =>
  Plan.price ⟨p,safe p x,fee,n,v,q⟩ k b (freeSlots p q m c) c

theorem amount_good (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) :
    Good (amount k b p fee q m c v) := by
  by_cases h : 16 ≤ c
  · have he : amount k b p fee q m c v =
        fun x => targetValue k b none q 0 fee v (safe p x) := by
      funext x n
      have hs : safe none (safe p x) = safe p x := by funext i; simp [safe]
      simp [amount,Plan.price,h,targetValue,hs]
    rw [he]
    have hg := target_good k b none q 0 fee hf hn
    refine ⟨fun x n => hg.nn _ n,?_⟩
    intro x y e n
    apply hg.mono _ n
    intro i
    unfold safe
    split
    · exact le_rfl
    exact e i
  let t := freeSlots p q m c
  let a := Plan.factor ⟨p,(fun _ => false),fee,0,v,q⟩ t
  have ha : 0 ≤ a := by
    unfold a Plan.factor
    cases p <;> positivity
  have he : amount k b p fee q m c v =
      fun x n => a * targetValue k b p c (t-c) fee v x n := by
    funext x n
    simp [amount,Plan.price,h,targetValue,a,Plan.factor,t]
  rw [he]
  exact (target_good k b p c (t-c) fee hf hn).scale ha

#print axioms amount_good
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
