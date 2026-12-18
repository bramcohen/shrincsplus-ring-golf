import Uniform2754OrdinaryHistoryMutedLater
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 14500
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run} {m : Paired.Mask}


namespace Witness.Discount
variable {P : Plan H → Prop}
structure Menu7 (q z : ℕ) (r : H → Choice) (b : H → Run) (P : Plan H → Prop) where
  choices : Finset (Plan H × ℚ)
  low : ∀ e ∈ choices, 0 ≤ e.2
  dark : ∀ e ∈ choices, ∀ j t, e.1 j = some t → r j = .plain .dark ∧ b j = .dark
  cover : ∀ o, P o →
    1 ≤ ∑ e ∈ choices, if subplan e.1 o then e.2 else 0

def grant7 (q z : ℕ) (r : H → Choice) (b : H → Run) (P : Plan H → Prop) :
    Menu7 q z r b P where
  choices := {(fun _ => none,1)}
  low := by simp
  dark := by simp
  cover := by intro _ _; simp [subplan]

def candidates7 (A B : Menu7 q z r b P) := (A.choices ×ˢ B.choices).filter agree
def mergeMenus (A B : Menu7 q z r b P) : Menu7 q z r b P where
  choices := ((candidates7 A B).image unionOf).image (pool (candidates7 A B))
  low := by
    intro i hi
    obtain ⟨o,_,rfl⟩ := mem_image.mp hi
    apply sum_nonneg
    intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
    exact mul_nonneg (A.low _ ha) (B.low _ hb)
  dark := by
    intro i hi
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
    intro j t h
    change unionOf v j = some t at h
    unfold unionOf at h
    split at h
    · rename_i y hy
      exact A.dark _ ha j y hy
    exact B.dark _ hb j t h
  cover := by
    intro o ho
    refine (one_le_mul_of_one_le_of_one_le (A.cover o ho) (B.cover o ho)).trans_eq ?_
    have h := aggregate (candidates7 A B) (fun i => if subplan i o then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,candidates7,sum_filter,sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have m := meetOf (a,b) o
    simp only at m
    unfold payOf
    split_ifs <;> simp_all


def eligible (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
    (k : Fin 4) (o : Plan H) := ∃ (a : H → Path) (w : Path) (A : Finset H),
    U ⊆ A ∧ Roster 28 q z (fun j => j ∈ suffix m k) A o ∧ meets a w 28 o ∧
    (∀ i,Choice.Matches (a i) w 28 (r i)) ∧ (∀ i,Models (a i) w 32 (b i)) ∧
    (∀ i,before (r i) k)
def anySlot (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H) (k d : Fin 4)
    (bad : d ∈ suffix m k) (pos : 0 < laterDue q z d r) : Menu7 q z (block U r) b (eligible q z r b m U k) where
  choices := offers 8 (laterDue q z d r) (bothDark (block U r) b) d
  low := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  dark := by
    intro i hi
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    intro l t he
    simp only [takeOne] at he
    split at he
    · rename_i h
      subst l
      have h := (mem_filter.mp hj).2
      unfold bothDark at h
      split at h
      · exact ⟨by assumption,h⟩
      contradiction
    contradiction

  cover := by
    rintro o ⟨a,w,A,sub,ho,me,hx,hy,beforeK⟩
    obtain ⟨B,V,t,p,dis,h⟩ := findSeparate (D:=fun j => j ∈ suffix m k) bad [0,1,2,3]
      (by fin_cases d <;> simp) ho
    have prior : ∀ i,before (r i) d := fun i l u c eq =>
      (beforeK i l u c eq).trans (mem_filter.mp bad).2.le
    have cost := laterPayment p dis hx prior (fun j hj => me j _ (h j hj).2)
    apply fraction _ _ pos cost _ (fun j hj => (h j (mem_filter.mp hj).1).2)
    intro j hj
    obtain ⟨mem,plain⟩ := mem_filter.mp hj
    have ne : j ∉ U := fun m => (h j mem).1 (sub m)
    have dark : block U r j=.plain .dark := by rw [block,if_neg ne,plain]
    have quiet := quietNext (hy j) (me j _ (h j mem).2).2
    have g : bothDark (block U r) b j = .dark := by rw [bothDark,if_pos dark,quiet]
    obtain ⟨eq,_,opts,_⟩ := p.2 j mem
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩,
      mem_image.mpr ⟨t j,listed _ _ _ eq (t j).small opts,rfl⟩⟩

def retain (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
    (k : Fin 4) : List (Fin 4) → Menu7 q z (block U r) b (eligible q z r b m U k)
  | [] => grant7 ..
  | d::ds =>
    if h : d ∈ suffix m k ∧ 0 < laterDue q z d r then
      mergeMenus (anySlot q z r b m U k d h.1 h.2) (retain q z r b m U k ds)
    else retain q z r b m U k ds

#print axioms retain
end Witness.Discount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
