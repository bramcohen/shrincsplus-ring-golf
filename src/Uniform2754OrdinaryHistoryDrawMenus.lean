import Uniform2754OrdinaryHistoryDrawPaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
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
