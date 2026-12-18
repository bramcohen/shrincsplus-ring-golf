import Uniform2754OrdinaryHistoryDiscount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16500
variable {H I : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}
  {x : Row H 8}


def remaining (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (V : Finset H) := retain q z r b m V d [0,1,2,3]

theorem collect (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (V : Finset H)
    (marked : ∀ j ∈ V,∃ l ≤ 8,∃ x,x < Geometry.size l ∧ markAt (a j) w (28+d.val) l x)
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ (remaining q z d m r b V).choices, if subplan f.1 o then f.2 else 0 := by
  let ds : List (Fin 4) := [0,1,2,3]
  have sorted : ds.Pairwise (fun i j => i.val < j.val) := by decide
  obtain ⟨o,h,me⟩ := afterSelection e hq v (ds.filter fun i => d.val < i.val)
    (sorted.filter _) (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2) V marked
  refine ⟨o,fun j t ht => (me j t ht).2,?_⟩

  apply (remaining q z d m r b V).cover o
  exact ⟨a,w,_,subset_union_right,padded ds h,me,hx,hy,prior⟩

/-- The first plan may use shifted marks. Each successful first assignment
    has its own disjoint continuation in word 7 and can reuse owners in word 8. -/
theorem jointCover (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (later : permits a w 32 q z (fun i => i ∈ loss a w 8 x))
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j)) (hy : ∀ j,Models (a j) w 32 (b j))
    (S : Finset I) (mass : I → ℚ) (V : I → Finset H) (valid : I → Prop)
    (low : ∀ i ∈ S,0 ≤ mass i)
    (funds : 1 ≤ ∑ i ∈ S,if valid i then mass i else 0)
    (marked : ∀ i ∈ S,valid i → ∀ j ∈ V i,∃ l ≤ 8,∃ y,y < Geometry.size l ∧
      markAt (a j) w (28+d.val) l y)
    (Y : Menu q z b x) :
    1 ≤ ∑ i ∈ S, if valid i then mass i *
      (∑ f ∈ (remaining q z d m r b (V i)).choices,if kept a w 28 f.1 then f.2 else 0) *
      (∑ k ∈ Y.choices,if kept a w 32 k.1 then k.2 else 0) else 0 := by
  obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy later
  have l := projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
    Y.choices Y.low (Y.cover o ok)
  refine funds.trans (sum_le_sum (fun i hi => ?_))
  split
  · rename_i u
    obtain ⟨p,pos,pay⟩ := collect prior e hq v (V i) (marked i hi u) hx hy
    have early := projectKept (a:=a) (w:=w) (s:=28) (o:=p) pos _
      (remaining q z d m r b (V i)).low pay
    rw [mul_assoc]
    exact le_mul_of_one_le_right (low i hi) (one_le_mul_of_one_le_of_one_le early l)
  exact le_rfl


#print axioms jointCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
