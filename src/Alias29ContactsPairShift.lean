import Alias29ContactsPairWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice}

abbrev later (b : ℕ) (g : H → Status) (r : H → Choice) := afterwards b g defer r
structure Flow (b u : ℕ) (g : H → Status) (r : H → Choice) : Prop where
  prior : Restrict b g
  paid : weight g u b (pickBand g r) ≠ 0
  idle : ∀ j, (r j).shape=.dark → (g j).live=false
  unique : ∀ j k, four r j → four r k → j=k

namespace Flow
variable (f : Flow b u g r)
include f
theorem age (j : H) :
    ageAt (b+1) (later b g r j) =
      if (r j).shape=.dark then min 4 (ageAt b (g j)+1)
      else if ((r j).shape.atSlot 3).live then 0 else 1 :=
  newAge (f.prior.1 j) (f.idle j) _

theorem off (j : H) (h : (r j).shape=.dark) : 0 < ageAt b (g j) :=
  Nat.pos_of_ne_zero (fun e => Bool.false_ne_true
    ((f.idle j h).symm.trans ((legalAge (f.prior.1 j)).1.mp e)))

theorem live : (atAge (b+1) (later b g r) 0).card = stays r := by
  unfold atAge stays
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  rw [f.age]
  by_cases h : (r j).shape=.dark
  · simp [h] <;> omega
  cases ((r j).shape.atSlot 3).live <;> simp [h]

theorem recent (j : H) :
    ageAt (b+1) (later b g r j)=1 ↔
      (r j).shape ≠ .dark ∧ ((r j).shape.atSlot 3).live=false := by
  rw [f.age]
  by_cases h : (r j).shape=.dark
  · have := f.off j h;simp [h];omega
  cases ((r j).shape.atSlot 3).live <;> simp [h]

theorem released :
    (atAge (b+1) (later b g r) 1).card + stays r = (engaged r).card := by
  simp only [atAge,stays,engaged,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [f.recent]
  by_cases h : (r j).shape=.dark
  · simp [h]
  cases ((r j).shape.atSlot 3).live <;> simp [h]

theorem shift (j : H) (a : ℕ) (l : 0<a) (h : a<3) :
    ageAt (b+1) (later b g r j) = a+1 ↔
      ageAt b (g j)=a ∧ (r j).shape=.dark := by
  rw [f.age]
  by_cases z : (r j).shape=.dark
  · simp [z] <;> omega
  cases ((r j).shape.atSlot 3).live <;> simp [z] <;> omega

theorem carry :
    atAge (b+1) (later b g r) 2 = atAge b g 1 := by
  ext j
  simp only [atAge,mem_filter,mem_univ,true_and]
  rw [f.shift j 1 (by decide) (by decide)]
  exact and_iff_left_of_imp (validBand f.paid j)

theorem remain :
    (atAge (b+1) (later b g r) 3).card ≤
      Fintype.card H - (atAge b g 1).card - (engaged r).card := by
  let A := atAge (b+1) (later b g r) 3
  have t : Disjoint A (atAge b g 1 ∪ engaged r) := by
    apply disjoint_left.mpr
    intro j e v
    obtain ⟨h,k⟩ := (f.shift j 2 (by decide) (by decide)).mp (mem_filter.mp e).2
    rcases mem_union.mp v with w|w
    · have m := (mem_filter.mp w).2;omega
    exact (mem_filter.mp w).2 k
  have v := card_le_univ (A ∪ (atAge b g 1 ∪ engaged r))
  rw [card_union_of_disjoint t,card_union_of_disjoint (disjointOne f.paid)] at v
  change A.card ≤ _
  omega
end Flow
#print axioms Flow.remain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
