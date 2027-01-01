import HeavyWordMask2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

variable {X Y : Type} [Fintype X] [Fintype Y]
  (f : X → Fin 4 → Prop) (g : Y → Fin 4 → Prop)

def avoid (I : Mask) := univ.filter fun x => ∀ i ∈ I, ¬ f x i

def missing {c n : ℕ} (v : (Fin c → X) × (Fin n → Y)) : Mask :=
  univ.filter fun i => (∀ a, ¬ f (v.1 a) i) ∧ (∀ b, ¬ g (v.2 b) i)

def powers (c n : ℕ) (I : Mask) :=
  (avoid f I).card^c * (avoid g I).card^n

theorem powers_eq (c n : ℕ) (I : Mask) :
    powers f g c n =
      (univ.filter fun v : (Fin c → X) × (Fin n → Y) => I ⊆ missing f g v).card := by
  have e : (univ.filter fun v : (Fin c → X) × (Fin n → Y) => I ⊆ missing f g v) =
      Fintype.piFinset (fun _ : Fin c => avoid f I) ×ˢ
        Fintype.piFinset (fun _ : Fin n => avoid g I) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Finset.subset_iff,missing,
      mem_product,Fintype.mem_piFinset,avoid]
    exact ⟨fun h => ⟨fun a i hi => (h i hi).1 a,fun b i hi => (h i hi).2 b⟩,
      fun h i hi => ⟨fun a => h.1 a i hi,fun b => h.2 b i hi⟩⟩
  rw [e,card_product,Fintype.card_piFinset,Fintype.card_piFinset]
  simp [powers]

def covers {c n : ℕ} (v : (Fin c → X) × (Fin n → Y)) :=
  ∀ i, (∃ a, f (v.1 a) i) ∨ ∃ b, g (v.2 b) i

theorem full_iff {c n : ℕ} (v : (Fin c → X) × (Fin n → Y)) :
    missing f g v = ∅ ↔ covers f g v := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [missing,mem_filter,mem_univ,true_and,covers]
  constructor
  · intro h i
    by_cases a : ∃ j, f (v.1 j) i
    · exact Or.inl a
    · exact Or.inr (by by_contra b; exact h i ⟨not_exists.mp a,not_exists.mp b⟩)
  · intro h i a
    rcases h i with ⟨j,b⟩|⟨j,b⟩
    · exact a.1 j b
    · exact a.2 j b

def count (c n : ℕ) := (recover (powers f g c n) ∅).toNat

theorem signed_eq (c n : ℕ) :
    recover (powers f g c n) ∅ =
      ((univ.filter fun v : (Fin c → X) × (Fin n → Y) => covers f g v).card : ℤ) := by
  rw [funext (powers_eq f g c n),exact_count]
  simp only [full_iff]

theorem count_eq (c n : ℕ) :
    count f g c n =
      (univ.filter fun v : (Fin c → X) × (Fin n → Y) => covers f g v).card := by
  rw [count,signed_eq,Int.toNat_natCast]

#print axioms powers_eq
#print axioms full_iff
#print axioms signed_eq
#print axioms count_eq
end GuardPower
end
end Uniform2752.Heavy.Middle
