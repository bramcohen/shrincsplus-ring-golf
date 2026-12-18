import Alias29ContactsPairCarry
import Uniform2754BlockCutPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice}

def unrestricted (b : ℕ) (g : H → Status) (r : H → Choice) :=
  (engaged r).filter fun j => 3 ≤ ageAt b (g j)
def newlyLate (b : ℕ) (g : H → Status) (r : H → Choice) :=
  (atAge b g 2) ∩ engaged r
def flags (b : ℕ) (g : H → Status) (a : ℕ) :=
  (atAge b g a).filter fun j => badge (g j) = 2

theorem ageTwoLate (f : Flow b u g r) {j : H} (h : j ∈ newlyLate b g r)
    (ordinary : badge (g j) ≠ 4) : 2 ≤ (r j).shape.first := by
  have d := (mem_filter.mp (mem_inter.mp h).2).2
  have a := (mem_filter.mp (mem_inter.mp h).1).2
  by_contra l
  apply f.paid
  apply prod_eq_zero (mem_univ j)
  rw [pickBand,band]
  cases e : g j with
  | centered | pending => simp [e, ageAt] at a
  | released t i rad m =>
    rw [e] at a ordinary
    change min 4 (b-t)=2 at a
    change premium rad m ≠ 4 at ordinary
    simp [Status.live, d, l, sideRate, Status.rate, enter, ordinary, show b-t=2 by omega]

theorem participating (f : Flow b u g r) :
    (engaged r).card = (atAge b g 0).card + (unrestricted b g r).card +
      (newlyLate b g r).card := by
  have e : newlyLate b g r = (engaged r).filter (fun j => ageAt b (g j) = 2) := by
    ext j
    simp [newlyLate,atAge,and_comm]
  rw [e]
  simp only [unrestricted,engaged,atAge,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases a : (r j).shape=.dark
  · simp [a,(f.off j a).ne']
  have l : ageAt b (g j) ≠ 1 := fun h => a (validBand f.paid j h)
  simp only [ne_eq,a,not_false_eq_true,if_true]
  split_ifs <;> omega

theorem expiring (f : Flow b u g r) :
    atAge (b+1) (later b g r) 3 = atAge b g 2 \ newlyLate b g r := by
  ext j
  simp only [newlyLate,mem_sdiff,mem_inter,atAge,engaged,mem_filter,mem_univ,true_and,
    f.shift j 2 (by decide) (by decide)]
  tauto

theorem ageThree (f : Flow b u g r) :
    (atAge (b+1) (later b g r) 3).card =
      (atAge b g 2).card - (newlyLate b g r).card := by
  rw [expiring f, newlyLate, card_sdiff_of_subset (inter_subset_left ..)]

theorem counts (f : Flow b u g r) :
    let k := (atAge b g 0).card
    let a := (atAge b g 1).card
    let m := (unrestricted b g r).card
    let t := (newlyLate b g r).card
    let G := later b g r
    (atAge (b+1) G 0).card = stays r ∧
    (atAge (b+1) G 1).card = k+m+t-stays r ∧
    (atAge (b+1) G 2).card = a ∧
    (atAge (b+1) G 3).card = (atAge b g 2).card-t ∧
    (atAge (b+1) G 3).card ≤ Fintype.card H-k-m-t-a ∧
    Fintype.card H - (atAge (b+1) G 0).card - (atAge (b+1) G 1).card -
      (atAge (b+1) G 2).card = Fintype.card H-k-m-t-a := by
  dsimp only
  refine ⟨f.live,?_,congrArg card f.carry,ageThree f,?_,?_⟩
  all_goals
    have h := f.released
    have a := f.remain
    rw [participating f] at h a
    try rw [f.live,f.carry]
    omega

#print axioms ageTwoLate
#print axioms counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
