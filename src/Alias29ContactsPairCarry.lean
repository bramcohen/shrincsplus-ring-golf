import Alias29ContactsPairWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
section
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

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

theorem mustExit (y : Choice) (t : y.radius=2 ∨ y.radius=4) :
    y.shape ≠ .dark ∧ (y.shape.atSlot 3).live=false := by
  cases y with
  | plain x => cases x <;> simp [Choice.radius,Run.wide,Choice.shape,Run.atSlot] at t ⊢ <;>
      split <;> rfl
  | muted i o l =>
    refine ⟨by simp [Choice.shape],?_⟩
    simp only [Choice.shape,Run.atSlot];split <;> rfl

theorem freshTag (h : has r 4 ↔ m.Nonempty) (j : H) :
    premium (r j).radius (defer r j) ≤ budget (tagOf m r) := by
  have v := (allPaid (r j)).1
  have c : ¬m.Nonempty → (r j).radius≠4 := fun x y => x (h.mp ⟨j,y⟩)
  have t : ¬has r 2 → (r j).radius≠2 := fun x y => x ⟨j,y⟩
  by_cases a : m.Nonempty
  · simp [tagOf,budget,a,premium];split <;> omega
  have z := c a
  by_cases e : has r 2
  · simp [tagOf,budget,a,e,premium];split <;> omega
  have := t e
  simp [tagOf,budget,a,e,premium];split <;> omega

namespace Flow
variable (f : Flow b u g r)
include f
theorem coveredShift {a t : ℕ} (l : 0<a) (h : a<3) (p : coveredBy b g a t) :
    coveredBy (b+1) (later b g r) (a+1) t := by
  intro j v
  obtain ⟨s,d⟩ := (f.shift j a l h).mp v
  simp only [later,afterwards,Status.after,d,if_true]
  exact p j s

theorem freshBound (h : has r 4 ↔ m.Nonempty) :
    coveredBy (b+1) (later b g r) 1 (tagOf m r) := by
  intro j v
  obtain ⟨s,d⟩ := (f.recent j).mp v
  simp only [later,afterwards,Status.after,s,d,Bool.false_eq_true,if_false,badge]
  exact freshTag h j

theorem zeroTag (h : has r 4 ↔ m.Nonempty) (v : (atAge (b+1) (later b g r) 1).card=0) :
    tagOf m r = 0 := by
  have none (j) (e : (r j).radius=2 ∨ (r j).radius=4) : False := by
    have y := (f.recent j).mpr (mustExit _ e)
    exact (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,y⟩⟩ :
      0 < (atAge (b+1) (later b g r) 1).card).ne' v
  have k : ¬m.Nonempty := by rintro e; obtain ⟨j,p⟩ := h.mpr e;exact none j (Or.inr p)
  have n : ¬has r 2 := by rintro ⟨j,p⟩;exact none j (Or.inl p)
  simp [tagOf,k,n]

theorem transition (h : has r 4 ↔ m.Nonempty) (t : Fits b g w) :
    Fits (b+1) (later b g r)
      (advanceWindow w (Fintype.card H) (engaged r).card (stays r) (tagOf m r)) := by
  let A := atAge (b+1) (later b g r) 3
  have sub : A ⊆ atAge b g 2 := by
    intro j v
    exact mem_filter.mpr ⟨mem_univ _,((f.shift j 2 (by decide) (by decide)).mp (mem_filter.mp v).2).1⟩
  have r0 := card_le_card sub
  have q : (engaged r).card + (atAge b g 1).card ≤ Fintype.card H := by
    have z := card_le_univ (atAge b g 1 ∪ engaged r)
    rw [card_union_of_disjoint (disjointOne f.paid)] at z;omega
  have p := f.released
  have v := t.x
  have s := t.y
  have n := t.capY.1
  let rem := min w.y (Fintype.card H-w.x-(engaged r).card)
  have z : min 4 A.card ≤ rem := by
    have k : A.card ≤ Fintype.card H - (atAge b g 1).card - (engaged r).card := f.remain
    unfold rem;omega
  unfold advanceWindow
  refine ⟨persist f.prior f.unique f.idle,f.live,by dsimp;omega,?_,z,
    f.freshBound h,f.coveredShift (by decide) (by decide) t.tx,?_,?_,t.capX,?_,?_⟩
  · rw [f.carry];exact t.x
  · change coveredBy _ _ _ (if rem=0 then 0 else w.ty)
    split
    · intro j lj
      have c : 0<A.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lj⟩⟩
      omega
    exact f.coveredShift (by decide) (by decide) t.ty
  · refine ⟨by dsimp;omega,?_,fun e => f.zeroTag h (by dsimp at e;omega)⟩
    dsimp;unfold tagOf;split_ifs <;> omega
  · have m := t.capY.2.1
    unfold within;dsimp;split_ifs <;> omega
  dsimp;omega
end Flow
#print axioms Flow.transition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
