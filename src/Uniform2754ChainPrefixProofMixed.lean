import Uniform2754ChainPrefixProofGroup
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


variable {u b : ℕ} {g : Fin n → Status} {w : Window}

def grid (n u b : ℕ) (w : Window) : List Half :=
  group 2 w.ty w.y ++ (group 3 w.tz w.z ++
    List.replicate (n-w.k-w.x-w.y-w.z) (startRate u b,startRate u b))

theorem noneLeft (n : ℕ) (ps : List Half) (F : ℕ → ℕ → ℚ) :
    schedule (List.replicate n 0 ++ ps) F = schedule ps F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : visit 0 F = F := by funext a l;simp [visit]
    rw [List.replicate_succ,List.cons_append,schedule,eq,ih]

theorem gridBound (hu : Width u) (hb : b<11) (h : Describes b g w) :
    Below (plan g u b) (grid n u b w) := by
  obtain ⟨Z,R,t⟩ := splitWindow h
  let f := tickets g u b
  let rest : Half := (startRate u b,startRate u b)
  have pr : 0 ≤ rest := by
    have s : 0 ≤ startRate u b := by unfold startRate;positivity
    exact ⟨s,s⟩
  have sr : Safe (List.replicate R.toList.length rest) := by
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    exact pr
  have join {xs ys : List Half} (x : Safe xs) (y : Safe ys) : Safe (xs ++ ys) := by
    intro i hi
    exact (List.mem_append.mp hi).elim (x i) (y i)
  have good (S : Finset (Fin n)) : Safe (S.toList.map f) := safeMap _ (posRate g u b) _
  have yp := grouped hu hb h.reach 2 w.ty (Or.inl rfl) (by have e := h.capY.1;omega)
    h.ty (atAge b g 2) (fun i hi => Or.inl (mem_filter.mp hi).2)
  have zp := grouped hu hb h.reach 3 w.tz (Or.inr rfl) (by have e := h.capZ.1;omega)
    h.tz Z (fun i hi => (t.zAge i hi).imp_right (fun eq => ⟨rfl,eq⟩))
  have rp := repeated f (posRate g u b) R.toList rest
    (fun i hi => spare hu hb h.reach.1 i (t.oldAge i (mem_toList.mp hi)))
  have kp := repeated f (posRate g u b) (young b g).toList 0
    (fun i hi => quiet hu hb h.reach.1 i (mem_toList.mp hi))
  have zr := attach (good Z) sr zp rp
  have yzr := attach (good (atAge b g 2)) (join (groupSafe 3 w.tz Z.card) sr) yp zr
  have all := attach (good (young b g)) (join (groupSafe 2 w.ty (atAge b g 2).card) (join (groupSafe 3 w.tz Z.card) sr)) kp yzr
  rw [length_toList R,t.restCount,t.zCount,h.y] at all
  have ord : (plan g u b).Perm (((young b g).toList ++ ((atAge b g 2).toList ++
      (Z.toList ++ R.toList))).map f) := by
    rw [plan,List.ofFn_eq_map]
    exact t.order.map f
  apply exchange ord
  simp only [List.map_append]
  intro F hF a l
  have eq := all F hF a l
  rw [noneLeft] at eq
  exact eq

theorem blockPrice (hu : Width u) (hb : b<11) (h : Describes b g w)
    (F : ℕ → ℕ → ℚ) (hF : ∀ i j, 0 ≤ F i j) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p false) (load p true)) ≤
      schedule (grid n u b w) F 0 0 := by
  rw [objective]
  exact gridBound hu hb h F hF 0 0

theorem entryPrice (hu : Width u) (hb : b<11) (h : Describes b g w) (a l : ℕ) :
    mass (plan g u b) a l ≤ mass (grid n u b w) a l :=
  gridBound hu hb h _ (fun i j => by split <;> norm_num) 0 0
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def Unique (b : ℕ) (g : Fin n → Status) :=
  Restrict b g ∧ ∀ i j, ageAt b (g i) < 4 → ageAt b (g i)=ageAt b (g j) →
    badge (g i) ≠ 1 → badge (g j) ≠ 1 → i=j

structure Tracks (b : ℕ) (g : Fin n → Status) (w : Window) : Prop where
  reach : Unique b g
  k : (atAge b g 0).card = w.k
  x : (atAge b g 1).card = w.x
  y : (atAge b g 2).card = w.y
  z : (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : w.tx≤2
  capY : w.ty≤2
  capZ : w.tz≤2
  size : w.k+w.x+w.y+w.z ≤ Fintype.card (Fin n)

theorem byAge (hu : Width u) (hb : b<11) (h : Unique b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (j : Fin n) (hj : ageAt b (g j)=a ∨ a=3 ∧ ageAt b (g j)=4) :
    tickets g u b j ≤ quoteRate a t (budget t) ∧
      (badge (g j)=1 ∨ ageAt b (g j)=4 → tickets g u b j ≤ quoteRate a t 1) := by
  have c := maxRate hu hb h.1 j false
  have d := maxRate hu hb h.1 j true
  have l := flatTop hu hb
  have tag := (legalAge (h.1.1 j)).2
  have e := cov j
  unfold tickets price
  generalize ageAt b (g j)=r at *
  generalize badge (g j)=s at *
  rcases hj with eq|⟨ea,er⟩
  · subst r
    have f := e rfl
    rcases ha with rfl|rfl <;> interval_cases t <;> rcases tag with rfl|rfl|rfl <;>
      norm_num [budget,Paired.gate,enter,quoteRate,Prod.mk_le_mk] at c d ⊢ <;> norm_num [budget] at f <;>
      (repeat' apply And.intro) <;> linarith
  · subst a; subst r
    norm_num [Paired.gate] at c d
    interval_cases t <;> norm_num [budget,quoteRate,Prod.mk_le_mk] <;> (repeat' apply And.intro) <;> linarith
theorem grouped (hu : Width u) (hb : b<11) (h : Unique b g)
    (a t : ℕ) (ha : a=2 ∨ a=3) (ht : t≤2) (cov : coveredBy b g a t)
    (S : Finset (Fin n)) (ages : ∀ i ∈ S, ageAt b (g i)=a ∨ a=3 ∧ ageAt b (g i)=4) :
    Below (S.toList.map (tickets g u b)) (group a t S.card) := by
  have e (i) (hi : i ∈ S) := byAge hu hb h a t ha ht cov i (ages i hi)
  refine pile _ (posRate g u b) S _ _ (fun i hi => (e i hi).1) ?_
  have special (i) (hi : i ∈ S) (f : ¬ tickets g u b i ≤ quoteRate a t 1) :
      ageAt b (g i) = a ∧ badge (g i) ≠ 1 := by
    have s := mt (e i hi).2 f
    have r := (legalAge (h.1.1 i)).2
    have y := ages i hi
    omega
  intro i hi f j hj f'
  obtain ⟨ai,bi⟩ := special i hi f
  obtain ⟨aj,bj⟩ := special j hj f'
  exact h.2 i j (by omega) (ai.trans aj.symm) bi bj


end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
