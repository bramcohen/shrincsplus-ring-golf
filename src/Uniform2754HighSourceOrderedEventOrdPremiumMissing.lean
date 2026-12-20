import Uniform2754HighSourceOrderedEventOrdPremiumSum

/-! Keep the missing Direct days and the open-sibling event joint.
This partition does not assume visit estimates conditional on readouts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))

def missing (b : Bucket q) : Finset ↥R :=
  univ.filter fun d => ¬ ∃ i, resolves k x (b i) (blockDay a R d)

theorem valid_iff_missing (b : Bucket q) :
    BlockValid k x a R b ↔ missing k x a R b ⊆ blockMask k x a R b := by
  constructor
  · intro hv d hd
    have h := (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change OpenJ k b (46 - (a + d.val.val + 1)) (a + d.val.val + 1)
      (Sibling (Event.path k x) (a + d.val.val))
    rw [show 46 - (a + d.val.val + 1) = 45 - (a + d.val.val) by omega]
    constructor
    · rcases hv d d.property with hj | ⟨i,hi⟩
      · exact hj
      · exact (h ⟨i,Or.inr hi⟩).elim
    · rintro ⟨i,hi⟩
      exact h ⟨i,Or.inl hi⟩
  · intro h d hd
    by_cases hr : ∃ i, resolves k x (b i) (a + d.val)
    · obtain ⟨i,hi|hi⟩ := hr
      · exact Or.inl (visitedJoined _ _ _ _ ⟨i,hi⟩)
      · exact Or.inr ⟨i,hi⟩
    have hm : (⟨d,hd⟩ : ↥R) ∈ missing k x a R b :=
      mem_filter.mpr ⟨mem_univ _,hr⟩
    have hj := (mem_filter.mp (h hm)).2.1
    simp only [blockDay, show ∀ t : ℕ, 46 - (t + 1) = 45 - t by intro t; omega] at hj
    exact Or.inl hj

def jointSlice (H : Fin q → Ticket → Prop) (F : Bucket q → ℚ) (S : Finset ↥R) :=
  avg (fun b : Bucket q => Masks.ind
    (history H b ∧ missing k x a R b = S ∧ S ⊆ blockMask k x a R b) * F b)

theorem valid_split (H : Fin q → Ticket → Prop) (F : Bucket q → ℚ) :
    avg (fun b => Masks.ind (history H b ∧ BlockValid k x a R b) * F b) =
      ∑ S, jointSlice k x a R H F S := by
  unfold jointSlice avg
  rw [← sum_div, sum_comm (s := (univ : Finset (Finset ↥R)))]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (missing k x a R b)]
  · simp [valid_iff_missing]
  · intro S _ hs
    simp [Masks.ind,Ne.symm hs]
  · simp

#print axioms valid_split
#print axioms valid_iff_missing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
