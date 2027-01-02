import Uniform2754OrdinaryHistoryDrawMenus
import Uniform2754OrdinaryExpansion
import Uniform2754OrdinaryPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
noncomputable section
set_option maxHeartbeats 2200000
section
open Contacts Cover PhysicalRanks Finset Paired Paths Batch Draws
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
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

open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
section
section
variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


/-- Fix the first selection before averaging the next row. -/
theorem beforeAverage (prior : ∀ i,before (r i) d) (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    let F := laterMass rules fuel q z d m r b a w
    let G := avg fun x : Row H 8 =>
      (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a
    (∃ s : H → ℕ, verifiedSuffix d w m a ≤ continued rule s F depth 254 (openOwners r b) (Ordinary2754.Second.need q z (i+1) 512 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
        x < size k ∧ s j = Wave.amount 512 10 k x - 2) ∨
    (∃ y ∈ openOwners r b, markAt (a y) w i 0 0 ∧ ∃ s : H → ℕ,
      verifiedSuffix d w m a ≤ continued rule s (fun V => F (insert y V)) depth 254 ((openOwners r b).erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2 - (∑ j,withheld d (r j))) ∅ * G ∧
      ∀ j, 0 < s j → ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k (s j)) := by
  have link (B : ℚ) (p : 1 ≤ B) :
      verifiedSuffix d w m a ≤ B * avg (fun x : Row H 8 =>
        (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a) := by
    apply (certAvg hq v d m a).trans
    refine le_trans ?_ (le_mul_of_one_le_left ?_ p)
    · apply avgMono
      intro x
      apply mul_le_mul_of_nonneg_right _ (finalNN w a)
      unfold Masks.ind
      split
      · rename_i yes
        obtain ⟨o,ok,hit⟩ := approve (a:=a) (w:=w) (r:=b) x hy yes.2
        exact projectKept (a:=a) (w:=w) (s:=32) (o:=o) (fun j t h => (hit j t h).2)
          (Y x).choices (Y x).low ((Y x).cover o ok)
      apply sum_nonneg
      intro k hk
      split
      · exact (Y x).low _ hk
      exact le_rfl
    unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    apply mul_nonneg _ (finalNN w a)
    apply sum_nonneg
    intro k hk
    split
    · exact (Y x).low _ hk
    exact le_rfl
  rcases weightedLater rules fuel prior e hq v hx hy rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
  · exact Or.inl ⟨s,link _ p,h⟩
  exact Or.inr ⟨y,free,root,s,link _ p,h⟩
end

variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


def nearHit (a : H → Path) (w : Path) (i : ℕ) (j : H) (n : ℕ) :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ ∃ x, markAt (a j) w i k x ∧
    x < size k ∧ n = Wave.amount 512 10 k x - 2
def farHit (a : H → Path) (w : Path) (i : ℕ) (j : H) (n : ℕ) :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ stripHit (a j) w i k n

def firstBill (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (a : H → Path) (w : Path) (rule : ℕ → ℕ → Move) (depth : ℕ) :=
  let i := 28+d.val
  let F := laterMass rules fuel q z d m r b a w
  let D := ∑ j,withheld d (r j)
  let U := openOwners r b
  expanded rule (nearHit a w i) F depth 254 U (Ordinary2754.Second.need q z (i+1) 512 - D) ∅ +
    ∑ y ∈ U.filter (fun y => markAt (a y) w i 0 0),
      expanded rule (farHit a w i) (fun V => F (insert y V)) depth 254 (U.erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2-D) ∅

def nextBill (a : H → Path) (w : Path) (Y : ∀ x : Row H 8,Menu q z b x) :=
  avg fun x : Row H 8 =>
    (∑ k ∈ (Y x).choices,if kept a w 32 k.1 then k.2 else 0) * finalValue w a

theorem massPositive (V : Finset H) : 0 ≤ laterMass rules fuel q z d m r b a w V := by
  apply sum_nonneg
  intro f hf
  split
  · exact (remaining rules fuel q z d m r b V).low _ hf
  exact le_rfl

theorem nextPositive (Y : ∀ x : Row H 8,Menu q z b x) : 0 ≤ nextBill a w Y := by
  unfold nextBill avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  apply mul_nonneg _ (finalNN w a)
  apply sum_nonneg
  intro k hk
  split
  · exact (Y x).low _ hk
  exact le_rfl

theorem firstPositive (rule : ℕ → ℕ → Move) (depth : ℕ) :
    0 ≤ firstBill rules fuel q z d m r b a w rule depth := by
  unfold firstBill
  exact add_nonneg (expandedNN (massPositive rules fuel) ..)
    (sum_nonneg fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)

/-- Each branch now sums only over contributors explicitly drawn or split off.
    Unobserved score assignments have disappeared. -/
theorem openPrice (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    verifiedSuffix d w m a ≤ firstBill rules fuel q z d m r b a w rule depth * nextBill a w Y := by
  by_cases e : Test d w a (fun j => j ∈ m)
  · rcases beforeAverage rules fuel prior e hq v hx hy Y rule depth with ⟨s,p,h⟩|⟨y,free,root,s,p,h⟩
    · apply p.trans
      apply mul_le_mul_of_nonneg_right _ (nextPositive Y)
      unfold firstBill
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)
      apply expandPaid (massPositive rules fuel) _ _ _ (Subset.refl _)
      intro j pos
      obtain ⟨k,l,u,x,hx',xu,eq⟩ := h j pos
      exact ⟨eq.symm ▸ (supported l u hx'.1 xu).1,h j pos⟩
    apply p.trans
    apply mul_le_mul_of_nonneg_right _ (nextPositive Y)
    unfold firstBill
    refine le_add_of_nonneg_of_le (expandedNN (massPositive rules fuel) ..) ?_
    refine le_trans ?_ (single_le_sum (fun _ _ => expandedNN (fun _ => massPositive rules fuel _) ..)
      (mem_filter.mpr ⟨free,root⟩))
    apply expandPaid (fun _ => massPositive rules fuel _) _ _ _ (Subset.refl _)
    intro j pos
    obtain ⟨k,l,u,x,xl,xu,_,eq⟩ := h j pos
    exact ⟨eq ▸ (supported l u xl.le xu).2,h j pos⟩
  rw [verifiedSuffix,if_neg e]
  exact mul_nonneg (firstPositive ..) (nextPositive Y)
end

variable (rules : Draws.Rules) (fuel : ℕ)
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


variable {X : Type}

def totalBill (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (p : X → H → Path) (w : Path) (rule : ℕ → ℕ → Move) (depth : ℕ)
    (Y : ∀ x : Row H 8,Menu q z b x) (P : Finset X) :=
  let i := 28+d.val
  let F := fun R : Finset X => fun V => ∑ x ∈ R,laterMass rules fuel q z d m r b (p x) w V * nextBill (p x) w Y
  let D := ∑ j,withheld d (r j)
  let U := openOwners r b
  groupPrice rule (fun x => nearHit (p x) w i) F depth 254 U (Ordinary2754.Second.need q z (i+1) 512 - D) ∅ P +
    ∑ y ∈ U,
      groupPrice rule (fun x => farHit (p x) w i) (fun R V => F R (insert y V)) depth 254 (U.erase y)
        (256-Wave.window q z (36-(i+1)) 256-q*2-D) ∅ (P.filter fun x => markAt (p x y) w i 0 0)

theorem combinedPrice (p : X → H → Path) (P : Finset X)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (hx : ∀ x ∈ P,∀ j,Choice.Matches (p x j) w 28 (r j))
    (hy : ∀ x ∈ P,∀ j,Models (p x j) w 32 (b j)) (Y : ∀ x : Row H 8,Menu q z b x)
    (rule : ℕ → ℕ → Move) (depth : ℕ) :
    (∑ x ∈ P, verifiedSuffix d w m (p x)) ≤ totalBill rules fuel q z d m r b p w rule depth Y P := by
  refine (sum_le_sum fun x h => openPrice (m:=m) rules fuel prior hq v (hx x h) (hy x h) Y rule depth).trans ?_
  unfold firstBill totalBill
  simp only [add_mul,sum_add_distrib,sum_mul]
  apply add_le_add
  · exact (populationSum rule (fun x => nearHit (p x) w (28+d.val))
      (fun x => laterMass rules fuel q z d m r b (p x) w)
      (fun x => nextBill (p x) w Y) depth 254 _ _ _ P).le
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have e := populationSum rule (fun x => farHit (p x) w (28+d.val))
    (fun x V => laterMass rules fuel q z d m r b (p x) w (insert y V))
    (fun x => nextBill (p x) w Y) depth 254 ((openOwners r b).erase y)
    (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-(∑ j,withheld d (r j))) ∅
    (P.filter fun x => markAt (p x y) w (28+d.val) 0 0)
  rw [sum_filter] at e
  exact e.le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
