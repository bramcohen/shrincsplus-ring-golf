import Uniform2754OrdinaryHistoryDrawMenus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch Draws
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}

def remaining (rules : Rules) (n : ℕ) (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (V : Finset H) := retain7 q z r b m V d rules n [0,1,2,3]

theorem collect (rules : Rules) (n : ℕ) (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (V : Finset H)
    (marked : ∀ j ∈ V,∃ l ≤ 8,∃ x,x < Geometry.size l ∧ markAt (a j) w (28+d.val) l x)
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ (remaining rules n q z d m r b V).choices, if subplan f.1 o then f.2 else 0 := by
  let ds : List (Fin 4) := [0,1,2,3]
  have sorted : ds.Pairwise (fun i j => i.val < j.val) := by decide
  obtain ⟨o,h,me⟩ := afterSelection e hq v (ds.filter fun i => d.val < i.val)
    (sorted.filter _) (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2) V marked
  refine ⟨o,fun j t ht => (me j t ht).2,?_⟩

  apply (remaining rules n q z d m r b V).cover o
  exact ⟨a,w,_,subset_union_right,padded ds h,me,hx,hy,prior⟩

def laterMass (rules : Rules) (n : ℕ) (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (a : H → Path) (w : Path) (V : Finset H) :=
  ∑ f ∈ (remaining rules n q z d m r b V).choices,
    if ∀ j t, f.1 j = some t → t.keeps 28 (a j) w then f.2 else 0

theorem weightedLater (rules : Rules) (n : ℕ) (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    let F := laterMass rules n q z d m r b a w
    (∃ s : H → ℕ, 1 ≤ continued rule s F depth 254 (openOwners r b) (Ordinary2754.Second.need q z (i+1) 512 - (∑ j,withheld d (r j))) ∅ ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
        x < size k ∧ s j = Wave.amount 512 10 k x - 2) ∨
    (∃ y ∈ openOwners r b, markAt (a y) w i 0 0 ∧ ∃ s : H → ℕ,
      1 ≤ continued rule s (fun V => F (insert y V)) depth 254 ((openOwners r b).erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2 - (∑ j,withheld d (r j))) ∅ ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k (s j)) := by
  have pays (V : Finset H)
      (marked : ∀ j ∈ V,∃ l ≤ 8,∃ x,x < size l ∧ markAt (a j) w (28+d.val) l x) :
      1 ≤ laterMass rules n q z d m r b a w V := by
    obtain ⟨o,keeps,pay⟩ := collect rules n prior e hq v V marked hx hy
    apply pay.trans
    apply sum_le_sum
    intro f hf
    by_cases h : subplan f.1 o
    · have ok := fun j t ht => keeps j t (h j t ht)
      rw [if_pos h,if_pos ok]
    rw [if_neg h]
    split
    · exact (remaining rules n q z d m r b V).low _ hf
    exact le_rfl
  rcases Discount.exactOpen hq v e.possible hx prior hy rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
  · refine Or.inl ⟨s,p.trans (continueBound _ _ _ ?_ _ _ _ _ _ (by simp)),h⟩
    intro V hv
    apply pays
    intro j hj
    obtain ⟨k,_,u,x,hit,xu,_⟩ := h j (hv j hj)
    exact ⟨k,u,x,xu,hit⟩
  refine Or.inr ⟨y,free,root,s,p.trans (continueBound _ _ _ ?_ _ _ _ _ _ (by simp)),h⟩
  intro V hv
  apply pays
  intro j hj
  rcases mem_insert.mp hj with rfl|m'
  · exact ⟨0,by decide,0,by decide,root⟩
  obtain ⟨k,_,u,x,_,xu,hit,_⟩ := h j (hv j m')
  exact ⟨k,u,x,xu,hit⟩

theorem weightedBoth (rules : Rules) (n : ℕ) (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) {x : Row H 8}
    (later : permits a w 32 q z (fun i => i ∈ loss a w 8 x)) (Y : Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    let F := laterMass rules n q z d m r b a w
    let G := ∑ k ∈ Y.choices,if kept a w 32 k.1 then k.2 else 0
    (∃ s : H → ℕ, 1 ≤ continued rule s F depth 254 (openOwners r b) (Ordinary2754.Second.need q z (i+1) 512 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
        x < size k ∧ s j = Wave.amount 512 10 k x - 2) ∨
    (∃ y ∈ openOwners r b, markAt (a y) w i 0 0 ∧ ∃ s : H → ℕ,
      1 ≤ continued rule s (fun V => F (insert y V)) depth 254 ((openOwners r b).erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k (s j)) := by
  obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy later
  have l := projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
    Y.choices Y.low (Y.cover o ok)
  rcases weightedLater rules n prior e hq v hx hy rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
  · exact Or.inl ⟨s,one_le_mul_of_one_le_of_one_le p l,h⟩
  exact Or.inr ⟨y,free,root,s,one_le_mul_of_one_le_of_one_le p l,h⟩
#print axioms weightedBoth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
