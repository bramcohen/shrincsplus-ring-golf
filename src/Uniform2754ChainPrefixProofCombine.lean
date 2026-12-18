import Uniform2754ChainPrefixProofGroup
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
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

#print axioms blockPrice
#print axioms entryPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
