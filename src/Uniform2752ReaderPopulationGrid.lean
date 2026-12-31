import Uniform2752ReaderPopulationRisk
import Uniform2752ReaderPopulationSlots

/-! Prepare the three inputs of installed_population. The nonce and
link partitions are unrelated and need not fix the exterior. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {Ω R S P : Type} [Fintype Ω] [Fintype R] [Fintype S] [Fintype P]

theorem off_size (live : Ω → Prop) (ε : ℚ)
    (h : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    (Fintype.card {z : Ω × R × S // ¬ live z.1} : ℚ) = ε * Fintype.card (Ω × R × S) := by
  let e : {z : Ω × R × S // ¬ live z.1} ≃ {o // ¬ live o} × R × S :=
    ⟨fun z => (⟨z.val.1,z.property⟩,z.val.2), fun y => ⟨(y.1.val,y.2),y.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Nat.cast_mul, h, mul_assoc]

variable {T : P → Type} [∀ p, Fintype (T p)]
    (proj : ∀ p, Ω × R × S → T p) (witness : ∀ p, T p → Prop)

def places (o : Ω) (r : R) (s : S) := ∑ p, ind (witness p (proj p (o,r,s)))

omit [Fintype Ω] [Fintype R] [Fintype S] [∀ p, Fintype (T p)] in
theorem places_card (o : Ω) (r : R) (s : S) :
    places proj witness o r s =
      (Fintype.card {p // witness p (proj p (o,r,s))} : ℚ) := by
  unfold places ind
  rw [sum_boole, Fintype.card_subtype]

omit [Fintype Ω] [Fintype R] [Fintype S] [∀ p, Fintype (T p)] in
theorem places_bound {M B D : Type} [Fintype M] [Fintype B] [Fintype D]
    (o : Ω) (r : R) (s : S)
    (place : {p // witness p (proj p (o,r,s))} ↪ (M ⊕ (B × Fin 26)))
    (pads : (B × Fin 3115008) ↪ D) :
    119808 * places proj witness o r s ≤ Fintype.card D + 119808 * (Fintype.card M : ℚ) := by
  rw [places_card]
  exact slot_count place pads

theorem grid_risk [∀ p, DecidableEq (T p)] (I : Ω → R → S → Prop) (bad : Ω × R × S → Prop)
    (hit : P → Ω × R × S → Prop)
    (cover : ∀ z : Ω × R × S, I z.1 z.2.1 z.2.2 → bad z ∨ ∃ p, hit p z)
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card (Ω × R × S) : ℚ) / 2^1500)
    (risk : ∀ p t, let s := univ.filter (fun z => proj p z = t)
      (∑ z ∈ s, ind (hit p z)) ≤
        s.card * (119808 * Short2755.Windows.floorQ * ind (witness p t))) :
    (∑ o, ∑ r, ∑ s, ind (I o r s)) ≤
      ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ o, ∑ r, ∑ s, places proj witness o r s := by
  have h := issue_total proj witness (fun z => I z.1 z.2.1 z.2.2) bad hit cover rare risk
  simpa only [places, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using h

omit [∀ p, Fintype (T p)] in
theorem grid_slots (live : Ω → Prop) (ε : ℚ) (star mid : Ω → R → S → ℚ)
    (size : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (on : ∀ o r s, live o → 119808 * places proj witness o r s ≤ star o r s + 119808 * mid o r s)
    (off : ∀ o r s, ¬ live o →
      places proj witness o r s ≤ 26 * 2^40 ∧ 0 ≤ star o r s ∧ 0 ≤ mid o r s) :
    119808 * (∑ o, ∑ r, ∑ s, places proj witness o r s) ≤
      (∑ o, ∑ r, ∑ s, star o r s) + 119808 * (∑ o, ∑ r, ∑ s, mid o r s) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) := by
  have h := slot_total (fun z : Ω × R × S => live z.1)
    (fun z => places proj witness z.1 z.2.1 z.2.2)
    (fun z => star z.1 z.2.1 z.2.2) (fun z => mid z.1 z.2.1 z.2.2) ε
    (off_size live ε size) (fun z => on z.1 z.2.1 z.2.2) (fun z => off z.1 z.2.1 z.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using h

theorem grid_links {A : Type} [Fintype A] [DecidableEq A] (group : Ω × R × S → A)
    (L : Ω → R → S → Prop) (N : ℕ)
    (bound : ∀ t, let s := univ.filter (fun z => group z = t)
      (∑ z ∈ s, ind (L z.1 z.2.1 z.2.2)) ≤ s.card * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ o, ∑ r, ∑ s, ind (L o r s)) ≤
      ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) *
        (6 * N * Short2755.Windows.floorQ^2) := by
  have h := linked_total group (fun z => L z.1 z.2.1 z.2.2) N bound
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using h

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
