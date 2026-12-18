import Uniform2754TransitionRelease
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice}

theorem flagBound {a : ℕ} (s : Restrict b g) (ha : a < 4) :
    (flags b g a).card ≤ 1 := by
  rw [card_le_one]
  intro j hj k hk
  simp [flags,atAge] at hj hk
  exact s.2 j k (by omega) (by omega) (by omega) (by omega)

theorem carryFlag (f : Flow b u g r) :
    flags (b+1) (later b g r) 2 = flags b g 1 := by
  rw [flags,flags,f.carry]
  apply filter_congr
  intro j hj
  have d := validBand f.paid j (mem_filter.mp hj).2
  simp [later,afterwards,Status.after,d]

theorem expiringFlag (f : Flow b u g r) :
    flags (b+1) (later b g r) 3 = flags b g 2 \ (flags b g 2 ∩ engaged r) := by
  ext j
  simp only [flags,mem_sdiff,mem_filter,mem_inter,atAge,engaged,mem_univ,true_and,
    f.shift j 2 (by decide) (by decide)]
  by_cases d : (r j).shape=.dark
  · simp [d,later,afterwards,Status.after]
  simp [d]

theorem freshFlag (f : Flow b u g r) :
    flags (b+1) (later b g r) 1 = univ.filter (fun j => two r j) := by
  ext j
  simp only [flags,atAge,mem_filter,mem_univ,true_and,f.recent]
  constructor
  · rintro ⟨⟨d,l⟩,a⟩
    simp only [later,afterwards,Status.after,d,l,Bool.false_eq_true,if_false,badge,premium] at a
    split at a
    · rename_i w
      rcases of_decide_eq_true w with q|q
      · have := q.1; omega
      · exact q
    contradiction
  intro y
  have h := isTwo r j y
  have x := mustExit (r j) (Or.inl h)
  refine ⟨x,?_⟩
  have v : defer r j = true := decide_eq_true (Or.inr y)
  simp [later,afterwards,Status.after,x.1,x.2,badge,premium,v,h]

theorem freshBit (f : Flow b u g r) :
    (flags (b+1) (later b g r) 1).card = if has r 2 then 1 else 0 := by
  rw [freshFlag f]
  split
  · rename_i hx
    have one : (univ.filter fun j => two r j) = {hx.choose} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      have h : two r hx.choose := ⟨hx,rfl⟩
      exact ⟨fun hj => uniqueTwo r j hx.choose hj h,fun e => e.symm ▸ h⟩
    rw [one,card_singleton]
  · rename_i hx
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun j hj => hx ⟨j,isTwo r j (mem_filter.mp hj).2⟩

def packed (b : ℕ) (g : H → Status) (a : ℕ) :=
  2*(atAge b g a).card + (flags b g a).card

theorem recover {a : ℕ} (s : Restrict b g) (ha : a < 4) :
    packed b g a / 2 = (atAge b g a).card ∧ packed b g a % 2 = (flags b g a).card := by
  unfold packed
  have h := flagBound s ha
  omega

theorem packedStep (f : Flow b u g r) :
    let k := (atAge b g 0).card
    let m := (unrestricted b g r).card
    let t := (newlyLate b g r).card
    let z := (flags b g 2 ∩ engaged r).card
    let G := later b g r
    packed (b+1) G 1 = 2*(k+m+t-stays r) + (if has r 2 then 1 else 0) ∧
    packed (b+1) G 2 = packed b g 1 ∧
    packed (b+1) G 3 = packed b g 2 - 2*t - z := by
  dsimp only
  unfold packed
  rw [(counts f).2.1, freshBit f, carryFlag f, f.carry, ageThree f, expiringFlag f,
    card_sdiff_of_subset (inter_subset_left ..)]
  have l : (newlyLate b g r).card ≤ (atAge b g 2).card :=
    card_le_card (inter_subset_left ..)
  have e : (flags b g 2 ∩ engaged r).card ≤ (flags b g 2).card := card_le_card (inter_subset_left ..)
  omega

#print axioms packedStep
#print axioms recover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
