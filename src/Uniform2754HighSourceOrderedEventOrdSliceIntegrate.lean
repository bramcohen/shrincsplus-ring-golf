import Uniform2754HighSourceOrderedEventOrdSlicePast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11)

def pastKey (x : Ticket) :=
  (Event.path k x, fun j : Fin (4*b.val) => Event.digits x j.val)

theorem pastKey_eq (x y : Ticket) :
    pastKey k b y = pastKey k b x ↔ targetPast k b x y := by
  unfold pastKey targetPast
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨hp,fun t ht => congrFun hd ⟨t,ht⟩⟩
  rintro ⟨hp,hd⟩
  exact ⟨hp,funext fun i => hd i.val i.isLt⟩

def pastEvent (H : Ticket → Prop) : Prop :=
  ∀ x, H x → ∀ y, targetPast k b x y → H y

/-- The first argument fixes the data at block entry. The second is
the ticket being averaged. Both may vary from one slice to another. -/
theorem past_integrate (H : Ticket → Prop) (hH : pastEvent k b H)
    (F : Ticket → Ticket → ℚ) (G : Ticket → ℚ)
    (hf : ∀ x, H x → ∀ y, targetPast k b x y → F y y = F x y)
    (hg : ∀ x, H x → ∀ y, targetPast k b x y → G y = G x)
    (h : ∀ x, H x → weight (targetPast k b x) (F x) ≤ probability (targetPast k b x) * G x) :
    weight H (fun y => F y y) ≤ weight H G := by
  apply weighted_parts H (pastKey k b)
  intro x hx
  have he : (fun y => H y ∧ pastKey k b y = pastKey k b x) = targetPast k b x := by
    funext y
    rw [pastKey_eq]
    exact propext ⟨And.right,fun hxy => ⟨hH x hx y hxy,hxy⟩⟩
  rw [he,fixed_value _ G _ (hg x hx)]
  apply le_trans _ (h x hx)
  unfold weight
  apply avgMono
  intro y
  by_cases hxy : targetPast k b x y
  · simp [hxy,hf x hx y hxy]
  simp [hxy]

#print axioms past_integrate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
