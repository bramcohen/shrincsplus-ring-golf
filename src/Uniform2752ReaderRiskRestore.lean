import Uniform2752ReaderRiskSingle

/-! Restoring any pair of raw replies within the fixed-side class
suffices for product counts. Mapping the two arguments separately
preserves this property even for maps sharing fixed data. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Uniform2754.Menu (Answer Label label mass)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

variable {Z A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

def imageMass (u : A → ℚ) (L : A → B) (a : B) : ℚ :=
  ∑ x ∈ univ.filter (fun x => L x = a), u x

theorem JointLaw.map {s : Finset Z} {obs : Z → A × A} {u v : A → ℚ}
    (law : JointLaw s obs u v) (L R : A → B) :
    JointLaw s (fun z => (L (obs z).1, R (obs z).2)) (imageMass u L) (imageMass v R) := by
  rintro ⟨a,b⟩
  let X := univ.filter fun x => L x = a
  let Y := univ.filter fun y => R y = b
  let good := s.filter fun z => (L (obs z).1, R (obs z).2) = (a,b)
  have cover (z : Z) (hz : z ∈ good) : obs z ∈ X ×ˢ Y := by
    have e := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst e⟩,
      mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd e⟩⟩
  have fibre (p : A × A) (hp : p ∈ X ×ˢ Y) :
      good.filter (fun z => obs z = p) = s.filter (fun z => obs z = p) := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    ext z
    simp only [good,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1,by rw [h.2]; exact Prod.ext (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩,h.2⟩⟩
  change (good.card : ℚ) = s.card * ((∑ x ∈ X, u x) * ∑ y ∈ Y, v y)
  rw [card_eq_sum_card_fiberwise (s := good) (t := X ×ˢ Y) (f := obs) cover, Nat.cast_sum]
  calc
    _ = ∑ p ∈ X ×ˢ Y, (s.card : ℚ) * (u p.1 * v p.2) := by
      exact sum_congr rfl fun p hp => by rw [fibre p hp,law p]
    _ = _ := by rw [← mul_sum, sum_product, sum_mul]; simp only [mul_sum]

def rawMass (_ : Answer) : ℚ := 1 / 2^256

theorem raw_label : imageMass rawMass label = mass := by
  funext x
  simp only [imageMass,rawMass,sum_const,nsmul_eq_mul,Uniform2754.Menu.mass,
    Uniform2754.Menu.fiber,mul_one_div]

private theorem equipartition (s : Finset Z) (obs : Z → A) (a : A)
    (le : ∀ b c, (s.filter fun z => obs z = b).card ≤ (s.filter fun z => obs z = c).card) :
    s.card = Fintype.card A * (s.filter fun z => obs z = a).card := by
  calc
    _ = ∑ b, (s.filter fun z => obs z = b).card :=
      card_eq_sum_card_fiberwise (s := s) (t := univ) (f := obs) (fun z _ => mem_univ (obs z))
    _ = ∑ _ : A, (s.filter fun z => obs z = a).card :=
      sum_congr rfl fun b _ => le_antisymm (le b a) (le a b)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

theorem restore_uniform [Nonempty A] (s : Finset Z) (obs : Z → A × A)
    (put : Z → A × A → Z)
    (keep : ∀ z ∈ s, ∀ a, put z a ∈ s)
    (read : ∀ z ∈ s, ∀ a, obs (put z a) = a)
    (undo : ∀ z ∈ s, ∀ a, put (put z a) (obs z) = z) :
    JointLaw s obs (fun _ => 1 / (Fintype.card A : ℚ)) (fun _ => 1 / (Fintype.card A : ℚ)) := by
    let n := fun a => (s.filter fun z => obs z = a).card
    have le (a b : A × A) : n a ≤ n b := by
      have back (z : Z) (hz : z ∈ s.filter fun z => obs z = a) : put (put z b) a = z := by
        obtain ⟨mem,eq⟩ := mem_filter.mp hz
        rw [← eq,undo z mem b]
      refine card_le_card_of_injOn (fun z => put z b) ?_ ?_
      · intro z hz
        have mem := (mem_filter.mp hz).1
        exact mem_filter.mpr ⟨keep z mem b,read z mem b⟩
      · intro z hz y hy eq
        exact (back z hz).symm.trans ((congrArg (fun v => put v a) eq).trans (back y hy))
    intro a
    have h := equipartition s obs a le
    rw [Fintype.card_prod] at h
    have pos : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [h]
    push_cast
    field_simp

theorem restore (s : Finset Z) (obs : Z → Answer × Answer)
    (put : Z → Answer × Answer → Z)
    (keep : ∀ z ∈ s, ∀ a, put z a ∈ s)
    (read : ∀ z ∈ s, ∀ a, obs (put z a) = a)
    (undo : ∀ z ∈ s, ∀ a, put (put z a) (obs z) = z) :
    JointLaw s (fun z => (label (obs z).1,label (obs z).2)) mass mass := by
  have raw : JointLaw s obs rawMass rawMass := by
    have h := restore_uniform s obs put keep read undo
    have size : (Fintype.card Answer : ℚ) = 2^256 := by
      rw [Fintype.card_fin]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [size] at h
    exact h
  have mapped := raw.map label label
  rw [raw_label] at mapped
  exact mapped

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
