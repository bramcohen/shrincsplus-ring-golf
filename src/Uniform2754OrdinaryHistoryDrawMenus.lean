import Uniform2754OrdinaryHistoryDraws
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
section
open Contacts Finset Paired
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {S U : Finset H} {o : Plan H}
  {C : Finset Wide.Ticket} {J h k : ℕ}


def coveredScores (J : ℕ) (C : Finset Wide.Ticket) (o : Plan H) (f : H → ℕ) (S : Finset H) :=
  ∀ i ∈ S,0 < f i → ∃ t ∈ C,t.credit J = f i ∧ o i=some t

theorem runValue (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (f : H → ℕ)
    (o : Plan H) (n h : ℕ) (S : Finset H) (k : ℕ)
    (ok : coveredScores J C o f S) (bound : ∀ i ∈ S,f i ≤ h) (pay : k ≤ ∑ i ∈ S,f i) :
    1 ≤ value (run J C rule n h S k) o := by
  induction n generalizing h S k with
  | zero => exact (unitValue o).symm.le
  | succ n ih =>
    rw [run]
    by_cases z : k=0
    · rw [if_pos z,unitValue]
    rw [if_neg z]
    cases rule h k with
    | stop => exact (unitValue o).symm.le
    | draw =>
      rw [stackValue]
      let F := fun V r => value (run J C rule n h V r) o
      have paid : 1 ≤ actualDraw S f k F :=
        actualPaid pay (Nat.pos_of_ne_zero z) fun V sub r p =>
          ih h V r (fun i hi => ok i (sub hi)) (fun i hi => bound i (sub hi)) p
      refine paid.trans (sum_le_sum fun i hi => ?_)
      rw [one_mul,stackValue]
      by_cases b : 0 < f i
      · obtain ⟨t,ht,eq,hit⟩ := ok i hi b
        have mem : f i ∈ live J C h :=
          mem_filter.mpr ⟨mem_image.mpr ⟨t,ht,eq⟩,b,bound i hi⟩
        refine le_trans ?_ (single_le_sum (fun v _ =>
          mul_nonneg (by positivity) (nonneg _ _)) mem)
        rw [joinValue]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_mul_of_one_le_left (nonneg _ _) (pickValue ?_)
        intro j hj
        rw [mem_singleton.mp hj]
        exact ⟨t,mem_filter.mpr ⟨ht,eq⟩,hit⟩
      rw [show f i=0 by omega,Nat.zero_min,Nat.cast_zero,zero_div,zero_mul]
      exact sum_nonneg fun v _ => mul_nonneg (by positivity) (nonneg _ _)
    | split c =>
      dsimp only
      by_cases cap : k ≤ c*h
      · rw [if_pos cap,stackValue]
        let F := fun V r => value (run J C rule n (belowHeight J C h) V r) o
        have paid : 1 ≤ topMass S f h k c F := by
          refine splitPaid pay cap bound (fun _ _ => nonneg _ _) ?_
          intro V sub r p lt
          apply ih _ _ _ (fun i hi => ok i (sub hi)) _ p
          intro i hi
          by_cases b : 0 < f i
          · obtain ⟨t,ht,eq,_⟩ := ok i (sub hi) b
            exact le_sup (f:=id) (b:=f i)
              (mem_filter.mpr ⟨mem_image.mpr ⟨t,ht,eq⟩,lt i hi⟩)
          omega
        let L := ((S.filter fun i => f i=h).powerset.filter fun U => U.card ≤ c)
        have sub : L ⊆ S.powerset.filter (fun U => U.card ≤ c) := by
          intro U hu
          obtain ⟨v,t⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp v).trans (filter_subset ..)),t⟩
        refine paid.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ => mul_nonneg zero_le_one (nonneg _ _))))
        apply sum_le_sum
        intro U hu
        rw [one_mul,joinValue]
        have a : 1 ≤ value (pick U (supportedAt J C h)) o := by
          apply pickValue
          intro i hi
          obtain ⟨mem,eq⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hu).1 hi)
          have hp : 0 < h := Nat.pos_of_ne_zero (by rintro rfl;simp [z] at cap)
          obtain ⟨t,ht,e,hit⟩ := ok i mem (eq.symm ▸ hp)
          exact ⟨t,mem_filter.mpr ⟨ht,e.trans eq⟩,hit⟩
        split
        · rw [unitValue,mul_one];exact a
        exact le_mul_of_one_le_left (nonneg _ _) a
      rw [if_neg cap,unitValue]

theorem paidCatalogue (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (n : ℕ)
    {t : H → Wide.Ticket} (sub : U ⊆ S) (pay : k ≤ ∑ i ∈ U,(t i).credit J)
    (valid : ∀ i ∈ U,t i ∈ C) (hit : ∀ i ∈ U,o i=some (t i)) :
    1 ≤ value (run J C rule n (ceiling J C) S k) o := by
  let f := fun i => if i ∈ U then (t i).credit J else 0
  refine runValue J C rule f o n _ _ _ ?_ ?_ ?_
  · intro i _ b
    have hi : i ∈ U := by by_contra ne;simp [f,ne] at b
    exact ⟨t i,valid i hi,(if_pos hi).symm,hit i hi⟩
  · intro i _
    unfold f
    split
    · rename_i hi
      exact le_sup (f:=id) (b:=(t i).credit J) (mem_image.mpr ⟨t i,valid i hi,rfl⟩)
    exact Nat.zero_le _
  unfold f
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  exact pay

#print axioms paidCatalogue
end

open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run}
  {m : Paired.Mask} {x : Row H 8}

abbrev Rules := Fin 4 → ℕ → ℕ → Move

def slot (d : Fin 4) (J : ℕ) (rule : Rules) (n : ℕ) (S : Finset H) (k : ℕ) :=
  run J (catalogue d J) (rule d) n (ceiling J (catalogue d J)) S k

def early (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
    (k d : Fin 4) (bad : d ∈ suffix m k) (rule : Rules) (n : ℕ) :
    Discount.Menu7 q z (Witness.block U r) b (Discount.eligible q z r b m U k) where
  choices := (slot d 8 rule n (openOwners (Witness.block U r) b) (laterDue q z d r)).choices
  low := (slot d 8 rule n (openOwners (Witness.block U r) b) (laterDue q z d r)).low
  dark := by
    intro e he i t hit
    exact (mem_filter.mp (safeRun 8 (catalogue d 8) (rule d) n _
      (openOwners (Witness.block U r) b) (laterDue q z d r) e he i t hit)).2
  cover := by
    rintro o ⟨a,w,A,sub,ho,me,hx,hy,beforeK⟩
    obtain ⟨B,V,t,p,dis,h⟩ := findSeparate (D:=fun j => j ∈ suffix m k) bad [0,1,2,3]
      (by fin_cases d <;> simp) ho
    have prior : ∀ i,before (r i) d := fun i l u c eq =>
      (beforeK i l u c eq).trans (mem_filter.mp bad).2.le
    have cost := laterPayment p dis hx prior (fun j hj => me j _ (h j hj).2)
    refine paidCatalogue 8 (catalogue d 8) (rule d) n ?_ cost ?_
      (fun i hi => (h i (mem_filter.mp hi).1).2)
    · intro i hi
      obtain ⟨mem,plain⟩ := mem_filter.mp hi
      have ne : i ∉ U := fun m => (h i mem).1 (sub m)
      have dark : Witness.block U r i=.plain .dark := by rw [Witness.block,if_neg ne,plain]
      have quiet := quietNext (hy i) (me i _ (h i mem).2).2
      exact mem_filter.mpr ⟨mem_univ _,dark,quiet⟩
    intro i hi
    obtain ⟨eq,_,opts,_⟩ := p.2 i (mem_filter.mp hi).1
    exact listed _ _ _ eq (t i).small opts

def retain7 (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
    (k : Fin 4) (rule : Rules) (n : ℕ) :
    List (Fin 4) → Discount.Menu7 q z (Witness.block U r) b (Discount.eligible q z r b m U k)
  | [] => Discount.grant7 ..
  | d::ds =>
    if h : d ∈ suffix m k then
      Discount.mergeMenus (early q z r b m U k d h rule n) (retain7 q z r b m U k rule n ds)
    else retain7 q z r b m U k rule n ds

def late (q z : ℕ) (b : H → Run) (x : Row H 8) (d : Fin 4)
    (bad : deficient b 8 x d) (rule : Rules) (n : ℕ) : Menu q z b x where
  choices := (slot d (ceilingDepth d) rule n (univ.filter fun i => b i=.dark)
    (floorDue q z d (Fintype.card H))).choices
  low := (slot d (ceilingDepth d) rule n (univ.filter fun i => b i=.dark)
    (floorDue q z d (Fintype.card H))).low
  dark := by
    intro e he i t hit
    exact (mem_filter.mp (safeRun (ceilingDepth d) (catalogue d (ceilingDepth d)) (rule d) n _
      (univ.filter fun i => b i=.dark) (floorDue q z d (Fintype.card H)) e he i t hit)).2
  cover := by
    intro o ho
    obtain ⟨B,V,t,p,h⟩ := findSlot bad [0,1,2,3] (by fin_cases d <;> simp) ho.1
    obtain ⟨cost,member⟩ := fromPart B V t d p
    refine paidCatalogue _ _ (rule d) n ?_ cost member (fun i hi => (h i hi).2)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,ho.2 i _ (h i hi).2⟩

def retain8 (q z : ℕ) (b : H → Run) (x : Row H 8) (rule : Rules) (n : ℕ) :
    List (Fin 4) → Menu q z b x
  | [] => grant q z b x
  | d::ds =>
    if h : deficient b 8 x d then
      mergeMenus (late q z b x d h rule n) (retain8 q z b x rule n ds)
    else retain8 q z b x rule n ds

#print axioms retain7
#print axioms retain8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
