import Uniform2754SmallDueWindow
import Uniform2754OrdinaryHistoryProbePickBandsDetail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Finset History2754Arrival
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
section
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

variable {H : Type} [Fintype H] [DecidableEq H] {b a : ℕ} {g : H → Status}

def start (s : Cohorts.Marked) : Window :=
  ⟨s.base.lit,s.base.one,s.base.two,s.base.three,s.one,s.two,s.three⟩

theorem fits (h : Well b g) : FullFits b g (start (Cohorts.detail b g)) := by
  have k : atAge b g 0 = Cohorts.live g := by
    ext j
    simp only [atAge,Cohorts.live,mem_filter,mem_univ,true_and,(legalAge (legalInput h j)).1]
  have x := ageEq (a:=1) h (by decide) (by decide)
  have y := ageEq (a:=2) h (by decide) (by decide)
  have z := ageEq (a:=3) h (by decide) (by decide)
  refine ⟨restricted h,congrArg Finset.card k,congrArg Finset.card x,congrArg Finset.card y,
    (congrArg Finset.card z).le,covered (a:=1) h (by decide),covered (a:=2) h (by decide),
    covered (a:=3) h (by decide),validTag h 1,validTag h 2,validTag h 3,?_⟩
  change (Cohorts.live g).card + (Cohorts.layer b 1 g).card + (Cohorts.layer b 2 g).card +
    (Cohorts.layer b 3 g).card ≤ _
  rw [←k,←x,←y,←z]
  have r := card_le_univ (atAge b g 0 ∪ atAge b g 1 ∪ atAge b g 2 ∪ atAge b g 3)
  have sep (i j : ℕ) (ne : i ≠ j) : Disjoint (atAge b g i) (atAge b g j) :=
    separateAges (Subset.refl _) (Subset.refl _) ne
  rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨sep 0 3 (by decide),sep 1 3 (by decide)⟩,sep 2 3 (by decide)⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨sep 0 2 (by decide),sep 1 2 (by decide)⟩),
    card_union_of_disjoint (sep 0 1 (by decide))] at r
  exact r
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
