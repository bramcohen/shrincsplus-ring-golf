import Uniform2754ChainPrefixProofBound
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def stack (p q : Half) : ℕ → List Half
  | 0 => []
  | n+1 => q :: List.replicate n p

theorem safeMap {α : Type} (f : α → Half) (h : ∀ i, 0 ≤ f i) (xs : List α) :
    Safe (xs.map f) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact h i

theorem repeated {α : Type} (f : α → Half) (h : ∀ i, 0 ≤ f i) (xs : List α)
    (p : Half) (l : ∀ i ∈ xs, f i ≤ p) :
    Below (xs.map f) (List.replicate xs.length p) := by
  induction xs with
  | nil => intro F _ a b;exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons]
    exact push (h x) (l x (by simp)) (safeMap f h xs)
      (ih (fun i hi => l i (List.mem_cons_of_mem _ hi)))

theorem pile {α : Type} [DecidableEq α] (f : α → Half) (h : ∀ i, 0 ≤ f i) (s : Finset α)
    (p q : Half) (l : ∀ i ∈ s, f i ≤ q)
    (single : ∀ i ∈ s, ¬ f i ≤ p → ∀ j ∈ s, ¬ f j ≤ p → i=j) :
    Below (s.toList.map f) (stack p q s.card) := by
  by_cases e : s.Nonempty
  · obtain ⟨i,hi,t⟩ : ∃ i ∈ s, ∀ j ∈ s.erase i, f j ≤ p := by
      by_cases z : ∃ i ∈ s, ¬ f i ≤ p
      · obtain ⟨i,hi,u⟩ := z
        exact ⟨i,hi,fun j hj => by
          obtain ⟨ne,hj⟩ := mem_erase.mp hj
          exact Classical.byContradiction fun b => ne (single i hi u j hj b).symm⟩
      obtain ⟨i,hi⟩ := e
      exact ⟨i,hi,fun j hj => Classical.byContradiction fun b => z ⟨j,(mem_erase.mp hj).2,b⟩⟩
    have perm : s.toList.Perm (i :: (s.erase i).toList) := by
      apply (List.perm_ext_iff_of_nodup s.nodup_toList (List.nodup_cons.mpr ⟨by simp, nodup_toList _⟩)).mpr
      intro j
      by_cases d : j=i
      · simp [d,hi]
      simp [d]
    apply exchange (perm.map f)
    have size : s.card = (s.erase i).toList.length+1 := by
      simpa using perm.length_eq
    rw [size,stack,List.map_cons]
    exact push (h i) (l i hi) (safeMap f h _)
      (repeated f h _ p (fun j hj => t j (mem_toList.mp hj)))
  · simp only [not_nonempty_iff_eq_empty.mp e,card_empty,stack,toList_empty,List.map_nil]
    intro F _ a b
    exact le_rfl
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b : ℕ} {g : Fin n → Status}

theorem divide (s t : Finset (Fin n)) (h : t ⊆ s) :
    s.toList.Perm (t.toList ++ (s \ t).toList) := by
  refine (List.perm_ext_iff_of_nodup s.nodup_toList
    (List.nodup_append'.mpr ⟨t.nodup_toList, nodup_toList _,?_⟩)).mpr ?_
  · intro i hi hi'
    exact (mem_sdiff.mp (mem_toList.mp hi')).2 (mem_toList.mp hi)
  · intro i
    simp only [mem_toList,List.mem_append,mem_sdiff]
    by_cases e : i ∈ t
    · exact iff_of_true (h e) (.inl e)
    simp [e]

def young (b : ℕ) (g : Fin n → Status) := atAge b g 0 ∪ atAge b g 1
def older (b : ℕ) (g : Fin n → Status) := (univ \ young b g) \ atAge b g 2

structure Pieces (b : ℕ) (g : Fin n → Status) (w : Window) (Z R : Finset (Fin n)) : Prop where
  order : (List.finRange n).Perm ((young b g).toList ++ ((atAge b g 2).toList ++ (Z.toList ++ R.toList)))
  youngCount : (young b g).card = w.k + w.x
  zCount : Z.card = w.z
  restCount : R.card = n-w.k-w.x-w.y-w.z
  zAge : ∀ i ∈ Z, ageAt b (g i) = 3 ∨ ageAt b (g i) = 4
  oldAge : ∀ i ∈ R, ageAt b (g i) = 4

theorem splitWindow {w : Window} (h : Describes b g w) :
    ∃ Z R, Pieces b g w Z R := by
  have y : (young b g).card = w.k+w.x := by
    rw [young,card_union_of_disjoint,h.k,h.x]
    exact disjoint_left.mpr (fun i x y => by
      have a : ageAt b (g i)=0 := (mem_filter.mp x).2
      have c : ageAt b (g i)=1 := (mem_filter.mp y).2
      omega)
  have sub : atAge b g 2 ⊆ univ \ young b g := by
    intro i
    simp [atAge,young];omega
  have o (i : Fin n) : i ∈ older b g ↔ 3 ≤ ageAt b (g i) := by
    simp [older,young,atAge];omega
  have cnt : (older b g).card = n-(w.k+w.x)-w.y := by
    rw [older,card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,y,h.y]
  have part : atAge b g 3 ⊆ older b g := fun i hi =>
    (o i).mpr (le_of_eq (mem_filter.mp hi).2.symm)
  have size := h.size
  rw [Fintype.card_fin] at size
  have capacity : w.z ≤ (older b g).card := by omega
  obtain ⟨Z,lo,hi,eq⟩ := Finset.exists_subsuperset_card_eq part h.z capacity
  refine ⟨Z,older b g \ Z,⟨?_,y,eq,?_,?_,?_⟩⟩
  · have p : (univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [←List.toFinset_finRange];exact List.toFinset_toList (List.nodup_finRange _)
    exact p.symm.trans ((divide _ _ (subset_univ (young b g))).trans
      (List.Perm.append_left _ ((divide _ _ sub).trans
        (List.Perm.append_left _ (divide _ _ hi)))))
  · rw [card_sdiff_of_subset hi,cnt,eq];omega
  · intro i v
    have z := (o i).mp (hi v)
    have r := mem_range.mp (ageBound i g b)
    omega
  · intro i v
    have z := (o i).mp (mem_sdiff.mp v).1
    have r := mem_range.mp (ageBound i g b)
    have ne : ageAt b (g i) ≠ 3 :=
      fun e => (mem_sdiff.mp v).2 (lo (mem_filter.mpr ⟨mem_univ i,e⟩))
    omega
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b u : ℕ} {g : Fin n → Status}

def quoteRate (a t v : ℕ) : Half :=
  (if a=2 ∧ t≠2 then 0 else (v:ℚ)/2048,(v:ℚ)/2048)

def tickets (g : Fin n → Status) (u b : ℕ) (j : Fin n) := price (g j) u b

theorem posRate (g : Fin n → Status) (u b : ℕ) (j : Fin n) : 0 ≤ tickets g u b j :=
  ⟨rateNonneg _ _ _ _,rateNonneg _ _ _ _⟩

theorem maxRate (hu : Width u) (hb : b<11) (h : Restrict b g) (j : Fin n) (d : Bool) :
    sideRate (g j) u b (some d) ≤ Paired.gate u b d (ageAt b (g j)) (badge (g j)) := by
  have z := h.1 j
  have y := (legalAge z).1
  rw [sideRate]
  split
  · rename_i q
    rw [y.mpr q];norm_num [Paired.gate,enter]
  rename_i q
  simpa only [Paired.gate,tariff,if_neg (mt y.mp q)] using tariffRate hu hb z (if d then 2 else 0)

theorem byAge (hu : Width u) (hb : b<11) (h : Limit4 b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (j : Fin n) (hj : ageAt b (g j)=a ∨ a=3 ∧ ageAt b (g j)=4) :
    tickets g u b j ≤ quoteRate a t (budget t) ∧
      (badge (g j)=1 ∨ ageAt b (g j)=4 → tickets g u b j ≤ quoteRate a t 1) := by
  have c := maxRate hu hb h.1 j false
  have d := maxRate hu hb h.1 j true
  have l := flatTop hu hb
  have tag := (legalAge (h.1.1 j)).2
  have ne := h.2 j
  have e := cov j
  unfold tickets price
  generalize ageAt b (g j)=r at *
  generalize badge (g j)=s at *
  rcases hj with eq|⟨ea,er⟩
  · subst r
    have f := e rfl
    have tt : s=1 ∨ s=4 := by omega
    rcases ha with rfl|rfl <;> interval_cases t <;> rcases tt with rfl|rfl <;>
      norm_num [budget,Paired.gate,enter,quoteRate,Prod.mk_le_mk] at c d ⊢ <;> norm_num [budget] at f <;>
      (repeat' apply And.intro) <;> linarith
  · subst a; subst r
    norm_num [Paired.gate] at c d
    interval_cases t <;> norm_num [budget,quoteRate,Prod.mk_le_mk] <;> (repeat' apply And.intro) <;> linarith
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def group (a t cnt : ℕ) := stack (quoteRate a t 1) (quoteRate a t (budget t)) cnt

theorem groupSafe (a t cnt : ℕ) : Safe (group a t cnt) := by
  have pos (v : ℕ) : 0 ≤ quoteRate a t v := by
    unfold quoteRate
    constructor
    · change (0:ℚ) ≤ if a=2 ∧ t≠2 then 0 else (v:ℚ)/2048
      split <;> positivity
    · change (0:ℚ) ≤ (v:ℚ)/2048
      positivity
  intro x hx
  cases cnt with
  | zero => simp [group,stack] at hx
  | succ n =>
    simp only [group,stack,List.mem_cons,List.mem_replicate] at hx
    rcases hx with rfl | ⟨_,rfl⟩ <;> exact pos _

theorem grouped (hu : Width u) (hb : b<11) (h : Limit4 b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (S : Finset (Fin n)) (ages : ∀ i ∈ S, ageAt b (g i)=a ∨ a=3 ∧ ageAt b (g i)=4) :
    Below (S.toList.map (tickets g u b)) (group a t S.card) := by
  have e (i) (hi : i ∈ S) := byAge hu hb h a t ha ht cov i (ages i hi)
  refine pile _ (posRate g u b) S _ _ (fun i hi => (e i hi).1) ?_
  have special (i) (hi : i ∈ S) (f : ¬ tickets g u b i ≤ quoteRate a t 1) :
      ageAt b (g i) = a ∧ badge (g i) = 4 := by
    have s := mt (e i hi).2 f
    have zn := h.2 i
    have r := (legalAge (h.1.1 i)).2
    have y := ages i hi
    omega
  intro i hi f j hj f'
  obtain ⟨ai,bi⟩ := special i hi f
  obtain ⟨aj,bj⟩ := special j hj f'
  exact h.1.2 i j (by omega) (ai.trans aj.symm) (by omega) (bi.trans bj.symm)

theorem quiet (hu : Width u) (hb : b<11) (h : Restrict b g)
    (i : Fin n) (hi : i ∈ young b g) : tickets g u b i ≤ 0 := by
  have c := maxRate hu hb h i false
  have d := maxRate hu hb h i true
  simp only [young,mem_union,atAge,mem_filter,mem_univ,true_and] at hi
  rcases hi with e|e <;> norm_num [e,Paired.gate,enter] at c d <;> exact ⟨c,d⟩

theorem spare (hu : Width u) (hb : b<11) (h : Restrict b g)
    (i : Fin n) (hi : ageAt b (g i)=4) : tickets g u b i ≤ (startRate u b,startRate u b) := by
  have c := maxRate hu hb h i false
  have d := maxRate hu hb h i true
  simp only [hi,Paired.gate,if_true] at c d
  exact ⟨c,d⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
