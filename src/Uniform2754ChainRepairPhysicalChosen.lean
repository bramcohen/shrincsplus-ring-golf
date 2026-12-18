import Uniform2754ChainRepairPhysicalReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

def Record.allowed (p : Policy) (r q s : ℕ) (d : Fin 4) (g : ℕ) : Record H → Prop
  | .direct _ => ¬(feasible q s d 1 g ∧ stop p 1 r g=some 0)
  | .ordered .. => True

def strict (p : Menu) (r q z s : ℕ) : List (Fin 4) → Finset H → List (Record H) → Prop
  | [],_,[] => True
  | d::ds,A,x::xs => x.allowed (p d A.card) r q s d (quota s q z d A.card) ∧
      strict p r q z s ds (x.output A) xs
  | _,_,_ => False

theorem chosen {p : Policy} (h : repaired p r q s d a w A g) :
    Pays (fun x : Record H => x.valid p r q s d a w A g ∧ x.allowed p r q s d g) (Record.cost s d) := by
  by_cases waive : feasible q s d 1 g ∧ stop p 1 r g=some 0
  · exact single (.ordered [] 1 g 0 A [])
      ⟨⟨Trail.done waive.1 waive.2,by simp [legalPacket]⟩,trivial⟩ (by simp [Record.cost,ticketCost])
  obtain ⟨S,e,k⟩ := record h
  refine ⟨S,fun i hi => ⟨⟨(e i hi).1,?_⟩,(e i hi).2⟩,k⟩
  cases i with
  | direct => exact waive
  | ordered => trivial

theorem sufficient (lo : 3 ≤ q) :
    feasible q s d 1 (quota s q z d A.card) := by
  have hi : quota s q z d A.card ≤512 := by
    unfold quota demand Wave.longGoal Wave.threshold
    split <;> omega
  unfold feasible capacity cut
  intro _
  split_ifs <;> norm_num <;> omega

variable [Fintype H] {R : Ranks H}
theorem narrowGather (p : Menu) (r : ℕ) (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val))
    (A : Finset H) (e : ∀ d ∈ ds, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ∀ d ∈ ds, deficit a w R s d)
    (paid : ∀ d ∈ ds,∀ k ∈ A,exposed (a k) w s d) :
    Pays (fun y => plan p r q z s a w ds A y ∧ strict p r q z s ds A y) (chargeList s ds) := by
  induction ds generalizing A with
  | nil => exact single [] (by simp [plan,strict]) (by simp [chargeList])
  | cons d ds ih =>
    obtain ⟨lt,u⟩ := List.pairwise_cons.mp sort
    have h := chosen (slot (p d A.card) r hs hq v (e d List.mem_cons_self)
      (free d List.mem_cons_self) A (paid d List.mem_cons_self))
    have next (x : Record H)
        (m : x.valid (p d A.card) r q s d a w A (quota s q z d A.card) ∧
          x.allowed (p d A.card) r q s d (quota s q z d A.card)) :
        Pays (fun y => plan p r q z s a w ds (x.output A) y ∧ strict p r q z s ds (x.output A) y) (chargeList s ds) := by
      refine ih u _ (fun i hi => e i (List.mem_cons_of_mem _ hi))
        (fun i hi => free i (List.mem_cons_of_mem _ hi)) ?_
      exact fun i hi => Record.extend m.1 (lt i hi) (paid i (List.mem_cons_of_mem _ hi))
    refine combine h next List.cons ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      simp at eq
      rcases eq with ⟨rfl,rfl⟩
      rfl
    exact fun x xs m u => ⟨⟨⟨m.1,u.1⟩,⟨m.2,u.2⟩⟩,by rw [chargeList]⟩

theorem narrowBlock (p : Menu) (r : ℕ) (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val)) :
    let ds := missing a w R s
    Pays (fun y => plan p r q z s a w ds (busy a w s) y ∧ strict p r q z s ds (busy a w s) y) (chargeList s ds) := by
  have h : ([0,1,2,3] : List (Fin 4)).Pairwise (fun i j => i.val < j.val) := by decide
  have f (i) (hi : i ∈ missing a w R s) : deficit a w R s i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  exact narrowGather p r hs hq v _ (h.filter _) _ (fun i hi => (e i).resolve_right (f i hi)) f
    (fun _ _ _ hj => Or.inl (mem_filter.mp hj).2)

#print axioms narrowBlock
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
