import Uniform2754ChainRepairPhysicalRecord
import Uniform2754ChainRepairPhysicalMerged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
abbrev Menu := Fin 4 → ℕ → Policy
def plan (p : Menu) (r q z s : ℕ) (a : H → Contacts.Path) (w : Contacts.Path) :
    List (Fin 4) → Finset H → List (Record H) → Prop
  | [],_,[] => True
  | d::ds,A,x::xs => x.valid (p d A.card) r q s d a w A (quota s q z d A.card) ∧
      plan p r q z s a w ds (x.output A) xs
  | _,_,_ => False

def chargeList (s : ℕ) : List (Fin 4) → List (Record H) → ℚ
  | [],[] => 1
  | d::ds,x::xs => x.cost s d * chargeList s ds xs
  | _,_ => 0

variable [Fintype H] {R : Ranks H}

theorem gather (p : Menu) (r : ℕ) (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val))
    (A : Finset H) (e : ∀ d ∈ ds, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ∀ d ∈ ds, deficit a w R s d)
    (paid : ∀ d ∈ ds,∀ k ∈ A,exposed (a k) w s d) :
    Pays (plan p r q z s a w ds A) (chargeList s ds) := by
  induction ds generalizing A with
  | nil => exact single [] (by simp [plan]) (by simp [chargeList])
  | cons d ds ih =>
    obtain ⟨lt,u⟩ := List.pairwise_cons.mp sort
    have h := record (slot (p d A.card) r hs hq v (e d List.mem_cons_self)
      (free d List.mem_cons_self) A (paid d List.mem_cons_self))
    have next (x : Record H)
        (m : x.valid (p d A.card) r q s d a w A (quota s q z d A.card)) :
        Pays (plan p r q z s a w ds (x.output A)) (chargeList s ds) := by
      refine ih u _ (fun i hi => e i (List.mem_cons_of_mem _ hi))
        (fun i hi => free i (List.mem_cons_of_mem _ hi)) ?_
      exact fun i hi => Record.extend m (lt i hi) (paid i (List.mem_cons_of_mem _ hi))
    refine combine h next List.cons ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      simp at eq
      rcases eq with ⟨rfl,rfl⟩
      rfl
    exact fun x xs m u => ⟨by rw [plan];exact ⟨m,u⟩,by rw [chargeList]⟩

theorem block (p : Menu) (r : ℕ) (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val)) :
    let ds := missing a w R s
    Pays (plan p r q z s a w ds (busy a w s)) (chargeList s ds) := by
  have h : ([0,1,2,3] : List (Fin 4)).Pairwise (fun i j => i.val < j.val) := by decide
  have f (i) (hi : i ∈ missing a w R s) : deficit a w R s i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  exact gather p r hs hq v _ (h.filter _) _ (fun i hi => (e i).resolve_right (f i hi)) f
    (fun _ _ _ hj => Or.inl (mem_filter.mp hj).2)

#print axioms block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
