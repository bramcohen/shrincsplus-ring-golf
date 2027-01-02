import Uniform2754OrdinaryHistoryPrefix
import Uniform2754OrdinaryGapLimits
import Uniform2754OrdinaryHistorySlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13500

section
open Contacts Finset Paired Paths Batch
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
section
open Contacts Cover PhysicalRanks Finset Paired Paths
set_option maxHeartbeats 2200000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {g : H → Status}
variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}

/-- The policy can depend on the history, the actual run and the rank row.
    It must be chosen before the physical assignment is summed. -/
abbrev Policy (H : Type) [Fintype H] [DecidableEq H] (q z : ℕ) :=
  (H → Status) → ∀ (r : H → Run) (x : Row H 8), Menu q z r x

def simple (H : Type) [Fintype H] [DecidableEq H] (q z : ℕ) : Policy H q z :=
  fun _ => fractional q z

def cheaper (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) : Policy H q z :=
  fun g r x =>
    let v := plainAfter g 8 r (fun _ => true)
    if charge u T v (policy g r x) ≤ charge u T v (grant q z r x)
    then policy g r x else grant q z r x

def rowPrice (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Run) (x : Row H 8) :=
  charge u T (plainAfter g 8 r (fun _ => true)) (policy g r x)

theorem avgNN (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Run) : 0 ≤ avg (rowPrice u T policy g r) :=
  div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (Nat.cast_nonneg _)

theorem paid [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (policy : Policy H q z) :
    (∑ a ∈ Fintype.piFinset S,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (rowPrice u T policy g r)) := by
  refine allRuns hu hw (by decide : 8<11) hp old
    (fun a => portion a w 8 q z * finalValue w a) _ (fun _ =>
      mul_nonneg (portionNN ..) (finalNN ..)) (fun _ _ => avgNN ..) ?_
  intro r _ V N sub ne model next
  exact funded hu hw old sub ne model (m:=fun _ => true) next cap (policy g r)

def cost (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) : Amount H :=
  value12 u defer (rowPrice u T policy)

theorem costNN (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Choice) : 0 ≤ cost u T policy g r :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (avgNN ..)

theorem bridge [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    {n : ℕ} (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    (policy : Policy (Fin n) q z) (d : Fin 4) :
    Bridge p key w 7 defer (suffixMean n 7 d w) (cost u T policy) := by
  intro S M g hp old r V N sub ne model nx
  refine le_trans ?_ (paid hu hw (fun j x hx => hp j x (sub j hx)) nx (by simpa using cap) policy)
  exact sum_le_sum fun _ _ => twelve (by simpa using hq) v (by decide : (7:Fin 11).val ≤ 7)
end

variable {n q z : ℕ}

/-- Joint prefix and last-twelve recurrence, without an all-rosters price or
    a separate projection/table hypothesis. -/
theorem priced (k : Fin 3) (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z)
    {T : ℕ → ℕ → ℚ} (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    (policy : Policy (Fin n) q z) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      raw (Event.width k) 7 d (cost (Event.width k) T policy) := by
  refine replay k n 7 d _ (costNN _ _ _) ?_
  intro a
  exact bridge (widthOK k) a.1.isLt hq v cap policy d

def proposed (k : Fin 3) (n : ℕ) (d : Fin 4) : ℚ :=
  let u := Event.width k
  let policy := cheaper u table8 (simple (Fin n) n (Ordinary2754.cap n))
  Load.unitCap k * raw u 7 d (cost u table8 policy)

theorem physical (k : Fin 3) (d : Fin 4) (lo : 3 ≤ n) (hi : n ≤ 28) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ proposed k n d :=
  priced k d le_rfl (Ordinary2754.forecast n lo hi).limits
    (T:=table8) (fun _ _ _ => le_rfl)
    (cheaper (Event.width k) table8 (simple (Fin n) n (Ordinary2754.cap n)))
end

variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {q z : ℕ} {d : Fin 4} {r : H → Choice} {b : H → Run}

/-- The initial miss is joined and unvisited. Its outer area is due even
    though the rank comparison itself lies in the partial prefix word. -/
def possible (a : H → Path) (w : Path) (d : Fin 4) :=
  ∃ R c y, beyond 7 d w a R c y

theorem quota (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) :
    ∃ V t, Disjoint (busy a w 28) V ∧
      Part 28 q z d (busy a w 28).card V t ∧
      ∀ j ∈ V, (t j).keeps 28 (a j) w := by
  obtain ⟨R,c,y,e⟩ := e
  let p := fun j => completePath (a j) (c j)
  let u := completePath w y
  let A := busy p u 28
  let J := depth 28 d A.card
  have h : J ≤ 8 := by unfold J depth;split <;> omega
  have eq : A = busy a w 28 := busyEq a w c y (by decide)
  have paid : ∀ i ∈ A,exposed (p i) u 28 d := fun _ hi => Or.inl (mem_filter.mp hi).2
  have joined : Joined (paths p) (46-(28+d.val+1)) (28+d.val+1) (Sibling u (28+d.val)) := by
    rw [show 46-(28+d.val+1)=45-(28+d.val) by omega]
    exact e.1
  have need : demand q z 28 d J ≤ ∑ i,scoreAt p u 28 d J i := by
    rw [demand,if_pos (by omega)]
    exact Wave.longBound (f:=frame u (28+d.val)) joined e.2.1 (by omega) hq v J
  obtain ⟨V,dis,pay⟩ := trimOverlap h paid need
  let f := fun i => if i ∈ A then 0 else scoreAt p u 28 d J i
  have ef (i) (hi : i ∈ V) : f i = scoreAt p u 28 d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt p u 28 d J i := by
    have l : invoice q z 28 d A.card ≤ ∑ j ∈ V,f j := pay.paid
    have g : (∑ j ∈ V,f j) < invoice q z 28 d A.card+f i := pay.trim i hi
    rw [ef i hi] at g;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,f j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (ef j hj).symm
  rw [←eq]
  refine ⟨V,t,dis,⟨le_trans pay.paid sm.ge,?_⟩,fun i hi =>
    ((t i).original _ _ (c i) y (by decide : 28+4 ≤ 36)).mp (ht i hi).2.2.2.2⟩
  intro i hi
  obtain ⟨l,m,n,k,_⟩ := ht i hi
  refine ⟨l,m,n,?_⟩
  change (∑ j ∈ V,(t j).credit J) < invoice q z 28 d A.card+(t i).credit J
  rw [sm,k,←ef i hi]
  exact pay.trim i hi

def bothDark (r : H → Choice) (b : H → Run) : H → Run :=
  fun j => if r j = .plain .dark then b j else .visit 0
def current (r : H → Choice) := fun j => (r j).run
def initial (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run) :=
  let n := used (current r)
  if (∀ j,r j = .plain ((r j).run)) ∧ 0 < invoice q z 28 d n then
    offers (depth 28 d n) (invoice q z 28 d n) (bothDark r b) d
  else {((fun _ => none : Plan H),(1:ℚ))}

theorem safe {e : Plan H × ℚ} (he : e ∈ initial q z d r b) :
    0 ≤ e.2 ∧ ∀ j t,e.1 j=some t → r j=.plain .dark ∧ b j=.dark := by
  unfold initial at he
  dsimp only at he
  split at he
  · obtain ⟨j,hj,ha⟩ := mem_biUnion.mp he
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
    intro i t hi
    simp only [takeOne] at hi
    split at hi
    · rename_i h
      subst i
      have v := (mem_filter.mp hj).2
      unfold bothDark at v
      split at v
      · exact ⟨by assumption,v⟩
      contradiction
    contradiction
  rw [mem_singleton] at he
  subst e
  simp

theorem firstCover (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (m : ∀ j,Choice.Matches (a j) w 28 (r j))
    (l : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ initial q z d r b, if subplan f.1 o then f.2 else 0 := by
  unfold initial
  dsimp only
  split
  · rename_i ok
    have eq : busy a w 28 = univ.filter fun j => current r j ≠ .dark := by
      ext j
      rw [busy,mem_filter,mem_filter]
      simp only [mem_univ,true_and,ne_eq,current]
      apply not_congr
      refine ⟨fun h => ?_,fun h => h ▸ (m j).1⟩
      by_contra ne
      obtain ⟨_,x,y⟩ := Run.span (m j).1.1 ne
      exact Run.definite (m j).1.1 le_rfl x (((m j).1.2 _ (x.trans_le y)).symm.trans
        (h.2 _ (x.trans_le y)))
    obtain ⟨V,t,dis,part,keep⟩ := quota hq v e
    rw [eq] at dis part
    let o : Plan H := fun j => if j ∈ V then some (t j) else none
    refine ⟨o,?_,fraction _ _ ok.2 part.1 ?_ (fun j hj => if_pos hj)⟩
    · intro j u hj
      unfold o at hj
      split at hj
      · rename_i hu;cases hj;exact keep _ hu
      contradiction
    intro j hj
    have dark : (r j).run = .dark := by
      by_contra ne
      exact disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,ne⟩) hj
    have hd : bothDark r b j = .dark := by
      rw [bothDark,if_pos ((ok.1 j).trans (congrArg Choice.plain dark))]
      exact quietNext (l j) (keep j hj)
    obtain ⟨i,u,c,_⟩ := part.2 j hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hd⟩,
      mem_image.mpr ⟨t j,listed _ _ _ i u c,rfl⟩⟩
  exact ⟨fun _ => none,by simp,by simp [subplan]⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
