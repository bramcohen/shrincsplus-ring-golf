import Uniform2752InteriorJointGuard
import Uniform2752InteriorParamDraw
import Uniform2752InteriorParamStrings
import Alias29ContactsPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
noncomputable section
open Finset Contacts Contacts.GuardMask
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

def score {H : Type} (m : H → ℕ) : ℕ → List H → ℕ
  | i, [] => if i = 15 then 1 else 0
  | i, x :: xs => if (i ||| m x) = i then 0 else score m (i ||| m x) xs

variable {H : Type} [Fintype H] [DecidableEq H] (a : H → Contacts.End) (b : Contacts.End)

theorem joinMask (C l : List H) :
    union a b (C ++ l) = (union a b C ||| union a b l) := by
  induction C with
  | nil => simp [union]
  | cons x C ih =>
    change (mask (a x) b ||| union a b (C ++ l)) = ((mask (a x) b ||| union a b C) ||| _)
    rw [ih,Nat.or_assoc]

theorem leastScore (C l : List H) (full : union a b (C ++ l) = 15)
    (least : ∀ v : List H, (∀ x ∈ v, x ∈ l) → union a b (C ++ v) = 15 →
      l.length ≤ v.length) :
    score (fun x => mask (a x) b) (union a b C) l = 1 := by
  induction l generalizing C with
  | nil =>
    rw [List.append_nil] at full
    simp [score,full]
  | cons x l ih =>
    have grow : (union a b C ||| mask (a x) b) ≠ union a b C := by
      intro eq
      have short : union a b (C ++ l) = 15 := by
        rw [joinMask] at full ⊢
        change (union a b C ||| (mask (a x) b ||| union a b l)) = 15 at full
        rwa [← Nat.or_assoc,eq] at full
      have := least l (fun _ h => List.mem_cons_of_mem _ h) short
      simp only [List.length_cons] at this; omega
    have next : union a b (C ++ [x]) = (union a b C ||| mask (a x) b) := by
      rw [joinMask]
      simp [union]
    rw [score,if_neg grow,← next]
    apply ih
    · simpa only [List.append_assoc,List.singleton_append] using full
    intro v sub done
    have bound := least (x :: v) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub t h))
      (by simpa only [List.append_assoc,List.singleton_append] using done)
    simpa using bound

theorem guardGrowth {C : List H} (g : Contacts.Guard a b) (x : InjTuple 4 H)
    (paid : orderMass (guardMin a b C) x ≠ 0) :
    score (fun t => mask (a t) b) (union a b C) x.toList = 1 := by
  have inSet := (guardMin_card a b (C := C) g).1
  obtain ⟨_,least⟩ := guardMin_spec a b ⟨_,inSet⟩
  obtain ⟨out,full⟩ := (mem_filter.mp inSet).2
  have data : x.1.val = (guardMin a b C).card ∧ ∀ i, x.2.1 i ∈ guardMin a b C := by
    by_contra no
    exact paid (by rw [orderMass,if_neg no])
  have sub : ∀ t ∈ x.toList, t ∈ guardMin a b C := by
    intro t ht
    rw [InjTuple.toList,List.mem_ofFn] at ht
    obtain ⟨i,rfl⟩ := ht
    exact data.2 i
  have len : x.toList.length = (guardMin a b C).card := by
    simpa [InjTuple.toList] using data.1
  have same : x.toList.toFinset = guardMin a b C := by
    apply eq_of_subset_of_card_le (fun t h => sub t (List.mem_toFinset.mp h))
    rw [List.toFinset_card_of_nodup x.nodup,len]
  apply leastScore
  · rw [← same] at full
    exact (union_perm a b (List.Perm.append_left C (List.toFinset_toList x.nodup))).symm.trans full
  intro v incl done
  have mem : v.toFinset ∈ guardSets a b C := by
    refine mem_filter.mpr ⟨mem_univ _,fun t ht => out t (sub t (incl t (List.mem_toFinset.mp ht))),?_⟩
    rw [union_eq_15] at done ⊢
    simpa only [List.mem_append,mem_toList,List.mem_toFinset] using done
  rw [len]
  exact (least _ mem).trans (List.toFinset_card_le _)
end
noncomputable section
open Finset Contacts.GuardMask
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

def finishStrict (W : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 15 then 1 else 0
  | h+1, i => ∑ j ∈ range 16, W j *
      (if (i ||| j) = i then 0 else finishStrict W h (i ||| j))

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem sumHead {h : ℕ} (f : (Fin (h+1) → Y) → ℕ) :
    ∑ p, f p = ∑ y : Y, ∑ p : Fin h → Y, f (Fin.cons y p) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Y) _ _ (fun _ => rfl)).symm

theorem finish_count (m : Y → ℕ) (small : ∀ x, m x < 16) (h i : ℕ) :
    finishStrict (cnt m) h i =
      ∑ p : Fin h → Y, score m i (List.ofFn p) := by
  induction h generalizing i with
  | zero =>
    rw [sum_eq_single_of_mem Fin.elim0 (mem_univ _)
      (fun x _ ne => (ne (funext fun j => Fin.elim0 j)).elim)]
    simp [finishStrict,score]
  | succ h ih =>
    rw [finishStrict,sum_range16 m small
      (fun j => if (i ||| j) = i then 0 else finishStrict (cnt m) h (i ||| j)),sumHead]
    refine sum_congr rfl fun y _ => ?_
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,score]
    by_cases eq : (i ||| m y) = i
    · simp [eq]
    · simp only [if_neg eq,ih]

def strictRow (inside outside : ℕ → ℕ) (h : ℕ) :=
  ∑ i ∈ range 16, inside i * finishStrict outside h i

theorem strict_count (a : X → ℕ) (m : Y → ℕ)
    (ha : ∀ x, a x < 16) (hm : ∀ x, m x < 16) (c h : ℕ) :
    strictRow (cnt (orTuple a (n := c))) (cnt m) h =
      ∑ v : Fin c → X, ∑ p : Fin h → Y, score m (orTuple a v) (List.ofFn p) := by
  unfold strictRow
  rw [sum_range16 _ (orTuple_lt a ha) (finishStrict (cnt m) h)]
  exact sum_congr rfl fun _ _ => finish_count m hm _ _

def interleave (h : ℕ) : ((Fin h → Fin 6) × (Fin h → Y)) ≃ (Fin h → Fin 6 × Y) where
  toFun p i := (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem offset_count (a : X → ℕ) (m : Fin 6 × Y → ℕ)
    (ha : ∀ x, a x < 16) (hm : ∀ x, m x < 16) (c h : ℕ) :
    (∑ o : Fin h → Fin 6, ∑ v : Fin c → X, ∑ w : Fin h → Y,
      score m (orTuple a v) (List.ofFn (fun i => (o i,w i)))) =
        strictRow (cnt (orTuple a (n := c))) (cnt m) h := by
  rw [strict_count a m ha hm,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (interleave h) _ _ (fun _ => rfl)
end
noncomputable section
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k : Fin 3} {q n : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {Y : Type}

def splitDraw (F : Family k q) (c : Case) (u : Program.Trace State 11)
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y)
    (z : ∀ i, B i) (x : Y) (a : Bucket q) (r : Ticket) :=
  ∑ t ∈ (members F c u).filter (fun t => code t a r = z ∧ F.mass t a r ≠ 0)
      with pair t a r = x, F.mass t a r

theorem split_exact (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y) (S : Finset Y)
    (into : ∀ t ∈ members F c u, ∀ a r, F.mass t a r ≠ 0 → pair t a r ∈ S)
    (z : ∀ i, B i) (a : Bucket q) (r : Ticket) :
    parts F c u code z a r = ∑ x ∈ S, splitDraw F c u code pair z x a r := by
  unfold splitDraw parts
  have maps : ∀ t ∈ (members F c u).filter (fun t => code t a r = z ∧ F.mass t a r ≠ 0),
      pair t a r ∈ S := fun t ht => into t (mem_filter.mp ht).1 a r (mem_filter.mp ht).2.2
  rw [sum_fiberwise_of_maps_to maps (fun t => F.mass t a r)]
  symm
  apply sum_subset
  · intro t ht
    obtain ⟨mem,eq,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,eq⟩
  · intro t ht out
    exact Classical.byContradiction fun ne => out (mem_filter.mpr
      ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,ne⟩)

def choices (q c : ℕ) (guards : Finset Y) :=
  powersetCard c (univ : Finset (Fin q)) ×ˢ guards

theorem outerCost_sum (live : supported F c u) (n : ℕ) (guards : Finset Y)
    (guardWeight : Y → ℚ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (endCap : ∑ y ∈ guards, guardWeight y ≤ terminal G (vert u.1 u.2 (Fin.last 11)))
    (L : ℚ) (pos : 0 ≤ L) :
    (∑ x ∈ choices q u.1.2.2.1.val guards,
      ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * guardWeight x.2 * L) ≤
      ((program n q G w).init u.1 * (program n q G w).guard
        (vert u.1 u.2 (Fin.last 11))) * L := by
  obtain ⟨x,hx,_⟩ := live
  have init : u.1 = start u.1.2.2.1 := by
    rw [← (mem_filter.mp hx).2]
    rfl
  unfold choices
  rw [← sum_mul,sum_product]
  have startBill : (program n q G w).init u.1 =
      ∑ _ ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
        ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) := by
    change initial n q u.1 = _
    rw [initial,if_pos init]
    simp [Boundary.binomial,card_powersetCard]
  rw [startBill]
  apply mul_le_mul_of_nonneg_right _ pos
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left endCap (by positivity)
end
noncomputable section
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k : Fin 3} {q n : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {Y : Type} {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}

theorem TokenSlice.weaken {f : Draw q} {a b : ℚ} (s : TokenSlice k f a) (le : a ≤ b) :
    TokenSlice k f b := by
  cases s with
  | ofRecords D fallback p g common cap nn cover positive h b0 geom hit budget price =>
    exact .ofRecords D fallback p g common cap nn cover positive h b0 geom hit budget (price.trans le)

structure StringData (F : Family k q) (c : Case) (u : Program.Trace State 11)
    (n : ℕ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (B : Fin 11 → Type) [∀ i, Fintype (B i)] (Y : Type) where
  law : ∀ i, StringLaw (B i)
  fit : ∀ i, (law i).price ≤ rowWeight u (program n q G w) i
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  pair : Desc k q → Bucket q → Ticket → Finset (Fin q) × Y
  guards : Finset Y
  weight : Y → ℚ
  guardCap : ∑ y ∈ guards, weight y ≤ terminal G (vert u.1 u.2 (Fin.last 11))
  into : ∀ t ∈ members F c u, ∀ a r, F.mass t a r ≠ 0 →
    pair t a r ∈ choices q u.1.2.2.1.val guards
  price : ∀ z : ∀ i, B i, ∀ x ∈ choices q u.1.2.2.1.val guards,
    ∃ cost, TokenSlice k (splitDraw F c u code pair z x) cost ∧
      cost ≤ ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * weight x.2 * ∏ i, (law i).weight (z i)

def StringData.rows (d : StringData F c u n G w B Y) (live : supported F c u) :
    TokenRows F c (program n q G w) u B (Finset (Fin q) × Y) where
  code := d.code
  w i := (d.law i).weight
  pos i := (d.law i).pos
  localBound i := (d.law i).bound.trans (d.fit i)
  active _ := choices q u.1.2.2.1.val d.guards
  draw := splitDraw F c u d.code d.pair
  cost z x := ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * d.weight x.2 * ∏ i, (d.law i).weight (z i)
  cover z a r := (split_exact d.code d.pair _ d.into z a r).le
  records z x hx := by
    obtain ⟨_,s,le⟩ := d.price z x hx
    exact s.weaken le
  outerCost z := outerCost_sum live n d.guards d.weight G w d.guardCap _
    (prod_nonneg fun i _ => (d.law i).pos (z i))

theorem rowsAtStrings
    (data : ∀ v : Program.Trace State 11, supported F c v →
      ∃ (A : Fin 11 → Type) (_ : ∀ i, Fintype (A i)) (Z : Type),
        Nonempty (StringData F c v n G w A Z)) :
    RowsAt F c (program n q G w) := by
  intro v live
  obtain ⟨A,fin,Z,⟨d⟩⟩ := data v live
  exact ⟨A,fin,Finset (Fin q) × Z,⟨d.rows live⟩⟩
end
noncomputable section
open Finset Contacts Contacts.GuardMask PhysicalRanks Bands InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def distance6 (i : Fin 6) : Fin 2049 :=
  match i.val with
  | 0 => 512
  | 1 => 513
  | 2 => 1024
  | 3 => 1025
  | 4 => 1536
  | _ => 1537

def centerMask (t x : Column) := mask (realize 0 x) (realize 0 t)

def outerMask (t : Column) (x : Fin 6 × Column) :=
  mask (realize (distance6 x.1) x.2) (realize 0 t)

abbrev Offsets := Σ h : Fin 5, Fin h.val → Fin 6

def orderedCount (c : ℕ) {h : ℕ} (o : Fin h → Fin 6) :=
  ∑ t : Column, ∑ v : Fin c → Column, ∑ w : Fin h → Column,
    score (outerMask t) (orTuple (centerMask t) v) (List.ofFn (fun i => (o i,w i)))

def strictTotal (c h : ℕ) :=
  ∑ t : Column, strictRow (cnt (orTuple (centerMask t) (n := c))) (cnt (outerMask t)) h

theorem sumOrdered (c h : ℕ) :
    ∑ o : Fin h → Fin 6, orderedCount c o = strictTotal c h := by
  unfold orderedCount strictTotal
  rw [sum_comm]
  exact sum_congr rfl fun t _ => offset_count (centerMask t) (outerMask t)
    (fun _ => mask_lt _ _) (fun _ => mask_lt _ _) c h

def guardUnit (g : ℚ) (c h : ℕ) :=
  g^h / (1020^(1+c+h) * (h.factorial : ℚ) * 2048^h)

def guardRate (g : ℕ → ℚ) (flag c : ℕ) :=
  ∑ h : Fin 5, (strictTotal c h.val : ℚ) * guardUnit (g flag) c h.val

def guardCost (g : ℚ) (c : ℕ) (x : Offsets) :=
  (orderedCount c x.2 : ℚ) * guardUnit g c x.1.val * 2^200

theorem guard_sum_exact (g : ℕ → ℚ) (flag c : ℕ) :
    ∑ x : Offsets, guardCost (g flag) c x = guardRate g flag c * 2^200 := by
  unfold guardCost guardRate
  rw [Fintype.sum_sigma,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  try dsimp only
  rw [← sum_mul,← sum_mul,← Nat.cast_sum,sumOrdered]

theorem guard_fit (g : ℕ → ℚ) (s : State) (ok : goodEnd s) :
    ∑ x : Offsets, guardCost (g s.2.1.val) s.2.2.1.val x ≤ terminal (guardRate g) s := by
  rw [guard_sum_exact,terminal,if_pos ok]
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
