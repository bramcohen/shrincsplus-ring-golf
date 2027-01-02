import Uniform2752ReaderTop

/-! Exact usable-tag census from ReaderC2Count2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Finset Short2755.Windows
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The empirical observation law and the count of unusable points
force an actual tag at every usable point. -/
theorem tag_presence {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    (Us : X → Prop) (tag : X → Option B) (obs : X → Y)
    (w : B → ℚ) (loss : ℚ) (law : B → Y → ℝ≥0∞)
    (wn : ∀ b, 0 ≤ w b) (wt : ∑ b, w b = 1 - loss)
    (mass : ∀ b, ∑ y, law b y = 1)
    (count : ∀ b y, castQ ((((univ.filter fun i => tag i = some b).filter
        fun i => obs i = y).card : ℚ) / Fintype.card X) =
      castQ (w b) * law b y)
    (lost : (Fintype.card {i // ¬ Us i} : ℚ) = loss * Fintype.card X)
    (idle : ∀ i, ¬ Us i → tag i = none) (i : X) :
    tag i = none ↔ ¬ Us i := by
  let _ : Nonempty X := ⟨i⟩
  let fibre := fun b => univ.filter fun j => tag j = some b
  have marginal (b : B) : ((fibre b).card : ℚ) / Fintype.card X = w b := by
    let n := fun y => ((fibre b).filter fun j => obs j = y).card
    have split : ∑ y, n y = (fibre b).card := by
      simpa only [n, mem_univ, filter_true] using
        sum_card_fiberwise_eq_card_filter (fibre b) univ obs
    have h : (∑ y, castQ ((n y : ℚ) / Fintype.card X)) = castQ (w b) := by
      calc
        _ = ∑ y, castQ (w b) * law b y := sum_congr rfl fun y _ => count b y
        _ = _ := by rw [← mul_sum, mass, mul_one]
    unfold castQ at h
    have nn (y : Y) : 0 ≤ ((↑((n y : ℚ) / Fintype.card X)) : ℝ) := by positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => nn y), ← Rat.cast_sum,
      show (∑ y, (n y : ℚ) / Fintype.card X) =
        (∑ y, (n y : ℚ)) / Fintype.card X by simp only [div_eq_mul_inv, sum_mul],
      ← Nat.cast_sum, split] at h
    have e := (ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (Rat.cast_nonneg.mpr (wn b))).mp h
    exact_mod_cast e
  let present := univ.filter fun j => tag j ≠ none
  let live := univ.filter Us
  have cover : ∑ b, (fibre b).card = present.card := by
    simp only [fibre, present, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    cases h : tag j <;> simp
  have size : (present.card : ℚ) = (1 - loss) * Fintype.card X := by
    have pos : (Fintype.card X : ℚ) ≠ 0 := by positivity
    rw [← cover, Nat.cast_sum, ← wt, sum_mul]
    exact sum_congr rfl fun b _ => (div_eq_iff pos).mp (marginal b)
  have partition : (live.card : ℚ) + (Fintype.card {j // ¬ Us j} : ℚ) = Fintype.card X := by
    rw [Fintype.card_subtype, ← Nat.cast_add]
    exact congrArg Nat.cast (show live.card + (univ.filter fun j => ¬ Us j).card =
      Fintype.card X by rw [← card_univ]; exact card_filter_add_card_filter_not _)
  have sub : present ⊆ live := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by
      by_contra h
      exact (mem_filter.mp hj).2 (idle j h)⟩
  have eq : present = live := by
    apply eq_of_subset_of_card_le sub
    have e : (live.card : ℚ) ≤ present.card := by linarith only [lost, partition, size]
    exact_mod_cast e
  refine ⟨fun empty hu => ?_, idle i⟩
  have h : i ∈ present := eq.symm ▸ (show i ∈ live from mem_filter.mpr ⟨mem_univ _, hu⟩)
  exact (mem_filter.mp h).2 empty

#print axioms tag_presence
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Finset
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2000

theorem replicate_loss {Ω H : Type} [Fintype Ω] [Fintype H] (Us : Ω → Prop) (loss : ℚ)
    (lost : (Fintype.card {o // ¬ Us o} : ℚ) = loss * Fintype.card Ω) :
    (Fintype.card {x : Ω × H // ¬ Us x.1} : ℚ) = loss * Fintype.card (Ω × H) := by
  let e : {x : Ω × H // ¬ Us x.1} ≃ {o // ¬ Us o} × H :=
    ⟨fun x => (⟨x.val.1, x.property⟩, x.val.2),
      fun x => ⟨(x.1.val, x.2), x.1.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, lost,
    Nat.cast_mul, mul_assoc]

#print axioms replicate_loss
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
