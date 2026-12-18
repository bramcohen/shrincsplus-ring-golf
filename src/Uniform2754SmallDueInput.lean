import Uniform2754SmallDueWindow
import Uniform2754OrdinaryHistoryProbePickBandsDetail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Finset History2754Arrival
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {b a : ℕ} {g : H → Status}

theorem legalInput (h : Well b g) (j : H) : Legal b (g j) := by
  have v := h.ready j
  cases e : g j <;> rw [e] at v
  · trivial
  · trivial
  exact ⟨v.1,v.2.2.1⟩

theorem ageEq (h : Well b g) (lo : 1 ≤ a) (hi : a ≤ 3) :
    atAge b g a = Cohorts.layer b a g := by
  ext j
  have v := legalInput h j
  unfold Cohorts.layer
  split
  · simp only [atAge,Cohorts.released,mem_filter,mem_univ,true_and]
    cases e : g j <;> rw [e] at v <;> simp [ageAt,Legal] at v ⊢ <;> omega
  simp only [atAge,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  cases e : g j <;> simp [ageAt] <;> omega

theorem tag (h : Well b g) (j : H) (small : ageAt b (g j) < 4) (extra : badge (g j) ≠ 1) :
    1 ≤ ageAt b (g j) ∧ ageAt b (g j) ≤ b ∧
    History2754Arrival.tagged g (b-ageAt b (g j)) 2 j ∧ badge (g j)=2 := by
  have ok := legalInput h j
  cases e : g j with
  | centered | pending => simp [e,badge] at extra
  | released w i r m =>
    rw [e] at ok small extra
    cases m
    · simp [badge,premium] at extra
    have l := h.plain j w i r e
    change min 4 (b-w) < 4 at small
    have we : w < b := ok.1
    change r ≠ 1 at extra
    have rr : r=2 := by omega
    have rev : b-ageAt b (.released w i r true)=w := by simp only [ageAt];omega
    rw [rev]
    exact ⟨by simp only [ageAt];omega,by simp only [ageAt];omega,⟨i,by rw [e,rr]⟩,rr⟩

theorem restricted (h : Well b g) : Restrict b g := by
  refine ⟨legalInput h,?_⟩
  intro j k small same extra equal
  have p := (tag h j small extra).2.2.1
  rw [same] at p
  exact h.marks _ _ (Or.inl rfl) _ _ p (tag h k (same ▸ small) (equal ▸ extra)).2.2.1

theorem covered (h : Well b g) (hi : a ≤ 3) :
    coveredBy b g a (Cohorts.marks b a g).card := by
  intro j e
  by_cases ex : badge (g j) = 1
  · rw [ex];unfold budget;split_ifs <;> decide
  obtain ⟨_,le,p,r⟩ := tag h j (by omega) ex
  rw [e] at le p
  have u : j ∈ Cohorts.marks b a g := by
    rw [Cohorts.marks,if_pos le]
    exact mem_filter.mpr ⟨mem_univ _,p⟩
  have := card_pos.mpr ⟨j,u⟩
  rw [r];unfold budget;split_ifs <;> omega

theorem validTag (h : Well b g) (a : ℕ) :
    fullWithin (Cohorts.layer b a g).card (Cohorts.marks b a g).card := by
  have c := card_le_card (Cohorts.within b a g)
  have l : (Cohorts.marks b a g).card ≤ 1 := by
    unfold Cohorts.marks;split
    · exact Cohorts.present h _
    simp
  unfold fullWithin
  omega
#print axioms restricted
#print axioms covered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
