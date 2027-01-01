import Uniform2752LargeFirstMarkerLists

/-! A common assignment summand for ordinary and named routes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)

def markerTrials (n c : ℕ) (keep : Fin xs.length → Fin q → Prop) : ℚ :=
  let G := gaps xs.toFinset
  ∑ a ∈ Contacts.Sieve.Small.supported n univ,
    let ys := List.ofFn a
    listFee G c a * ∑ e : Pick xs ys ↪ Fin q,
      if (∀ j, f.marker p t (age xs ys j) (coordX xs ys j) (e j)) ∧
          (∀ j, keep j (e (.inl j))) then (1 : ℚ) else 0

theorem assignments_full (ys : List Marker) (ok : Pick xs ys → Fin q → Prop) :
    assignments xs ys ok =
      ∑ e : Pick xs ys ↪ Fin q, if ∀ i, ok i (e i) then (1:ℚ) else 0 := by
  unfold assignments
  split
  · rfl
  next h =>
    symm
    exact sum_eq_zero fun e _ => (h (pick_size e)).elim

theorem marker_ite {P Q : Prop} (a : Decidable P) (b : Decidable Q) (e : P ↔ Q) :
    @ite ℚ P a 1 0 = @ite ℚ Q b 1 0 := by
  cases propext e
  rw [Subsingleton.elim a b]

theorem route_trials (n c : ℕ) :
    routePrice f p t xs n c = markerTrials f p t xs n c (fun _ _ => True) := by
  rw [route_univ,choices_interior]
  unfold markerTrials
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  unfold markerPrice
  rw [assignments_full]
  refine sum_congr rfl fun e _ => ?_
  refine marker_ite _ _ ?_
  exact (and_iff_left (fun _ => trivial)).symm

theorem named_trials (n c : ℕ) (i : Fin xs.length) (l : Fin q) :
    namedRoute f p t xs n c i l =
      markerTrials f p t xs n c (fun j y => j = i → y = l) := by
  rw [named_univ,choices_interior]
  unfold markerTrials
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  unfold byMarker
  rw [assignments_full]
  refine sum_congr rfl fun e _ => ?_
  refine marker_ite _ _ ?_
  constructor
  · intro h
    exact ⟨fun j => (h j).1,fun j hj => (h (.inl j)).2 (congrArg Sum.inl hj)⟩
  rintro ⟨marks,tag⟩ j
  exact ⟨marks j,fun h => (congrArg e h).trans (tag i rfl)⟩

#print axioms route_trials
#print axioms named_trials
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
