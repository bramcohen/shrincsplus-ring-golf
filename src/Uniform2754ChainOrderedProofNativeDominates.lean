import Uniform2754ChainOrderedProofNativePaid
import Uniform2754ChainOrderedProofNativeTally
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}

def countBill (n : ℕ) (k : Fin 3) (p : Fin 44) (tag : Status → Census.Group) (C : Multiset Census.Group) :=
  if p.val < 40 then
    ∑ m ∈ Census.terms p, Census.amount k p (if p.val < 36 then 36 else 40) (m.val+3) tag C
  else ∑ r ∈ Icc 3 n, Census.amount k p 44 r tag C

def retag (merge : Bool) (i : Census.Group) : Census.Group :=
  if merge ∧ i.1=3 then (2,i.2) else i

def collapse (i : Census.Group) : Census.Group := if i.1<4 then (0,1) else i

theorem retagEq (b : ℕ) (merge : Bool) :
    Census.grouped b merge = retag merge ∘ Census.grouped b false := by
  funext s
  cases s <;> cases merge <;> simp [Census.grouped,retag]
  split_ifs <;> simp_all <;> omega

theorem collapseEq (b : ℕ) : Census.coarse b = collapse ∘ Census.grouped b false := by
  funext s
  cases s <;> simp [Census.coarse,Census.grouped,collapse]
  split_ifs <;> simp_all <;> omega

def Covers (n : ℕ) (k : Fin 3) (p : Fin 44) (tag : Status → Census.Group) (change : Census.Group → Census.Group)
    (w : Window) (Y : Pay) : Prop :=
  ∀ m a h (y : Fin n → Census.Group), Counts w (Single.projectedWindow w n a h m) y →
    countBill n k p tag (univ.val.map (change ∘ y)) ≤ Y m a h

theorem dominatesFrom {tag : Status → Census.Group} {change : Census.Group → Census.Group}
    (eq : tag = change ∘ Census.grouped b.val false)
    (e : Covers n k p tag change w Y) :
    Dominates (n:=n) b u w (Census.totalBill k p tag) Y := by
  intro g h f m l x pos
  let t := Single.updated b.val g (picked x)
  change countBill n k p tag (Census.groups tag t) ≤ _
  have q : Census.groups tag t = univ.val.map (change ∘ Census.grouped b.val false ∘ t) := by
    rw [eq]
    rfl
  rw [q]
  exact e _ _ _ _ (tally h x pos)

theorem dominatesGrouped {merge : Bool}
    (e : Covers n k p (Census.grouped b.val merge) (retag merge) w Y) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val merge)) Y :=
  dominatesFrom (retagEq ..) e

def compressed (n c r : ℕ) : Multiset Census.Group :=
  Multiset.replicate c (5,1) + Multiset.replicate r (0,1) +
    Multiset.replicate (n-c-r) (4,1)

theorem constantMap (s : Finset (Fin n)) (F : Fin n → Census.Group) (x : Census.Group)
    (h : ∀ i ∈ s, F i = x) : s.val.map F = Multiset.replicate s.card x := by
  calc
    _ = s.val.map (fun _ => x) := Multiset.map_congr rfl (fun i hi => h i hi)
    _ = _ := Multiset.map_const' _ _

theorem compressCounts {v : Window} {y : Fin n → Census.Group} (d : Counts w v y) :
    ∃ r, r ≤ v.x+v.y+v.z+w.z ∧ v.k+r ≤ n ∧
      univ.val.map (collapse ∘ y) = compressed n v.k r := by
  let s := univ.filter (fun i => (y i).1=5)
  let t := univ.filter (fun i => (y i).1<4)
  let a := univ.filter (fun i => (y i).1=4)
  have cover : s ∪ t ∪ a = univ := by
    ext i
    have hi := (d.kind i).1
    simp [s,t,a]
    omega
  have dis : Disjoint s t := by
    simp [disjoint_left,s,t] <;> omega
  have dis' : Disjoint (s ∪ t) a := by
    rw [disjoint_left]
    simp [s,t,a] <;> omega
  have cs : s.card=v.k := d.center
  have card : v.k + t.card + a.card = n := by
    have q := congrArg Finset.card cover
    rw [card_union_of_disjoint dis',card_union_of_disjoint dis,cs,card_univ,Fintype.card_fin] at q
    exact q
  refine ⟨t.card,?_,by omega,?_⟩
  · let z := fun j : ℕ => univ.filter fun i => (y i).1=j
    have sub : t ⊆ z 0 ∪ z 1 ∪ z 2 ∪ z 3 := by
      intro i hi
      simp [t,z] at hi ⊢
      omega
    apply le_trans (card_le_card sub)
    apply le_trans (card_union_le _ _)
    apply Nat.add_le_add _ d.old
    apply le_trans (card_union_le _ _)
    apply Nat.add_le_add _ d.z
    exact (card_union_le _ _).trans (Nat.add_le_add d.x.le d.yCount.le)
  have reps : s.val + t.val + a.val = univ.val := by
    have eq (x y : Finset (Fin n)) (h : Disjoint x y) : x.val+y.val=(x ∪ y).val :=
      congrArg Finset.val (Finset.disjUnion_eq_union x y h)
    rw [eq s t dis,eq _ _ dis',cover]
  rw [← reps,Multiset.map_add,Multiset.map_add]
  have ha : a.card=n-v.k-t.card := by omega
  unfold compressed
  rw [← cs,← (show a.card=n-s.card-t.card from by omega)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply constantMap
    intro i hi
    have ei := (mem_filter.mp hi).2
    simp [collapse,Prod.ext_iff,ei,d.plain i (by omega)]
  · apply constantMap
    intro i hi
    simp [collapse,(mem_filter.mp hi).2]
  · apply constantMap
    intro i hi
    have ei := (mem_filter.mp hi).2
    simp [collapse,Prod.ext_iff,ei,d.plain i (by omega)]

theorem dominatesCoarse
    (e : ∀ m a h r, let v := Single.projectedWindow w n a h m
           r ≤ v.x+v.y+v.z+w.z → v.k+r ≤ n →
           countBill n k p (Census.coarse b.val) (compressed n v.k r) ≤ Y m a h) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y := by
  apply dominatesFrom (collapseEq ..)
  intro m a h y d
  obtain ⟨r,c,t,eq⟩ := compressCounts d
  rw [eq]
  exact e m a h r c t
#print axioms dominatesGrouped
#print axioms dominatesCoarse
def perAge (d a q : ℕ) : Multiset Census.Group :=
  if q=1 then Multiset.replicate d (a,1)
  else (a,q) ::ₘ Multiset.replicate (d-1) (a,1)

def hist (merge : Bool) (sizes tiers : ℕ → ℕ) :=
  (∑ a ∈ range 6, perAge (sizes a) a (tiers a)).map (retag merge)

def limit (w v : Window) (a : ℕ) :=
  budget (if a=0 then v.tx else if a=1 then v.ty else if a=2 then w.ty else w.tz)

structure Allowed (w v : Window) (n : ℕ) (sizes tiers : ℕ → ℕ) : Prop where
  center : sizes 5=v.k
  x : sizes 0=v.x
  y : sizes 1=v.y
  z : sizes 2≤v.z
  old : sizes 3≤w.z
  total : ∑ a ∈ range 6, sizes a = n
  badges : ∀ a ∈ range 6, tiers a = 1 ∨
    (a<4 ∧ 0<sizes a ∧ (tiers a=2 ∨ tiers a=4) ∧ tiers a ≤ limit w v a)

private theorem asSum (s : Finset (Fin n)) (y : Fin n → Census.Group) :
    (∑ i ∈ s, ({y i} : Multiset Census.Group)) = s.val.map y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,ih,insert_val_of_notMem h,Multiset.map_cons,Multiset.singleton_add]

theorem groupedAge {v : Window} {y : Fin n → Census.Group} (d : Counts w v y) (a : ℕ) :
    ∃ q, (q=1 ∨ (a<4 ∧ 0<countAt y a ∧ (q=2 ∨ q=4) ∧ q ≤ limit w v a)) ∧
      (univ.filter fun i => (y i).1=a).val.map y = perAge (countAt y a) a q := by
  let s := univ.filter fun i => (y i).1=a
  by_cases h : ∃ i ∈ s, (y i).2 ≠ 1
  · obtain ⟨i,e,h⟩ := h
    have hi : (y i).1=a := (mem_filter.mp e).2
    have fe : (y i).2 ≤ limit w v a := by rw [←hi];exact d.fees i
    refine ⟨(y i).2, Or.inr ⟨Nat.lt_of_not_ge (fun g => h (d.plain i (by omega))),
      card_pos.mpr ⟨i,e⟩,((d.kind i).2.resolve_left h),fe⟩,?_⟩
    have plain : (s.erase i).val.map y = Multiset.replicate (s.erase i).card (a,1) := by
      apply constantMap
      intro j hj
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      have hj' : (y j).1=a := (mem_filter.mp m).2
      exact Prod.ext hj' (by by_contra q; exact ne (d.unique j i (hj'.trans hi.symm) q h))
    change s.val.map y = perAge s.card a (y i).2
    have q : s.val = i ::ₘ (s.erase i).val := by
      rw [←insert_val_of_notMem (notMem_erase i s),insert_erase e]
    rw [perAge,if_neg h,q,Multiset.map_cons,plain,card_erase_of_mem e]
    exact congrArg (fun x => x ::ₘ Multiset.replicate (s.card-1) (a,1)) (Prod.ext hi rfl)
  refine ⟨1,Or.inl rfl,?_⟩
  rw [perAge,if_pos rfl]
  apply constantMap
  intro i hi
  exact Prod.ext (mem_filter.mp hi).2 (by by_contra q;exact h ⟨i,hi,q⟩)

theorem histogram {v : Window} {y : Fin n → Census.Group} (d : Counts w v y) (merge : Bool) :
    ∃ sizes tiers, Allowed w v n sizes tiers ∧ univ.val.map (retag merge ∘ y) = hist merge sizes tiers := by
  choose q hq eq using groupedAge d
  have hit : ∀ i ∈ (univ : Finset (Fin n)), (y i).1 ∈ range 6 :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (d.kind i).1)
  have size : ∑ a ∈ range 6, countAt y a = n := by
    simpa [countAt] using sum_fiberwise_of_maps_to (g:=fun i => (y i).1) hit (fun _ => (1:ℕ))
  refine ⟨countAt y,q,⟨d.center,d.x,d.yCount,d.z,d.old,size,fun a _ => hq a⟩,?_⟩
  have re := sum_fiberwise_of_maps_to (g:=fun i => (y i).1) hit (fun i => ({y i} : Multiset Census.Group))
  rw [←Multiset.map_map,hist]
  congr 1
  rw [←asSum,←re]
  exact sum_congr rfl fun i _ => (asSum _ y).trans (eq i)

theorem groupedPrices {merge : Bool}
    (h : ∀ m a r sizes tiers, Allowed w (Single.projectedWindow w n a r m) n sizes tiers →
      countBill n k p (Census.grouped b.val merge) (hist merge sizes tiers) ≤ Y m a r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val merge)) Y := by
  apply dominatesGrouped
  intro m a r y d
  obtain ⟨sizes,tiers,ok,eq⟩ := histogram d merge
  rw [eq]
  exact h _ _ _ _ _ ok
#print axioms groupedPrices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
