import Uniform2754ChainRepairSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [DecidableEq H]
def joinSet (A : Finset H) (xs : Row H) := A ∪ (xs.map Prod.fst).toFinset

theorem nextMember {s : ℕ} {d : Fin 4} {x : H × Ticket}
    {xs : Row H} {g r : ℕ} {A : Finset H}
    (e : allowed s d r g A xs) (h : x ∈ xs) : legal s d x.2 ∧ x.1 ∉ A := by
  induction xs generalizing r g A with
  | nil => contradiction
  | cons y ys ih =>
    cases r with
    | zero => simp [allowed] at e
    | succ r =>
      obtain ⟨j,t⟩ := y
      rw [allowed] at e
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨e.2.2.1,e.2.1⟩
      obtain ⟨l,n⟩ := ih e.2.2.2.2 h
      exact ⟨l,fun bad => n (mem_insert_of_mem bad)⟩

theorem recorded {s : ℕ} {d : Fin 4} {x : H × Ticket}
    {xs : Row H} {g : ℕ} {A : Finset H}
    (e : request s d g A xs) (h : x ∈ xs) : legal s d x.2 ∧ x.1 ∉ A := by
  rcases e with u | ⟨_,i,t,rfl,n,m,_⟩
  · exact nextMember u h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨m,n⟩

def schedule (s q z : ℕ) : List (Fin 4) → Finset H → List (Row H) → Prop
  | [],_,[] => True
  | d::ds,A,xs::ys => request s d (quota s q z d A.card) A xs ∧
      schedule s q z ds (joinSet A xs) ys
  | _,_,_ => False

def factor (s q z : ℕ) : List (Fin 4) → Finset H → List (Row H) → ℚ
  | [],_,[] => 1
  | d::ds,A,xs::ys => weight (cut s d) (quota s q z d A.card) xs *
      factor s q z ds (joinSet A xs) ys
  | _,_,_ => 0

variable [Fintype H] {a : H → Path} {w : Path} {R : Ranks H} {s q z : ℕ}
theorem gatherRows (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val)) (A : Finset H)
    (e : ∀ d ∈ ds, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ∀ d ∈ ds, deficit a w R s d)
    (paid : ∀ d ∈ ds,∀ k ∈ A,exposed (a k) w s d) :
    Pays (fun ys => schedule s q z ds A ys ∧ ∀ xs ∈ ys, occurs s a w xs)
      (factor s q z ds A) := by
  induction ds generalizing A with
  | nil => exact single [] (by simp [schedule]) (by simp [factor])
  | cons d ds ih =>
    obtain ⟨lt,u⟩ := List.pairwise_cons.mp sort
    have p := chooseRow hs hq v (e d List.mem_cons_self) (free d List.mem_cons_self)
      A (paid d List.mem_cons_self)
    have next (xs : Row H)
        (r : request s d (quota s q z d A.card) A xs ∧ occurs s a w xs) :
        Pays (fun ys => schedule s q z ds (joinSet A xs) ys ∧ ∀ x ∈ ys, occurs s a w x)
          (factor s q z ds (joinSet A xs)) := by
      refine ih u _ (fun i hi => e i (List.mem_cons_of_mem _ hi))
        (fun i hi => free i (List.mem_cons_of_mem _ hi)) ?_
      intro i hi j hj
      rcases mem_union.mp hj with k|k
      · exact paid i (List.mem_cons_of_mem _ hi) j k
      obtain ⟨⟨l,t⟩,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp k)
      have c : t.d=d := (recorded r.1 ht).1.1
      exact earlier (t:=t) (by rw [c];exact lt i hi) (r.2 _ ht)
    refine combine p next List.cons ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      simp at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    intro i ys hi hy
    exact ⟨⟨by rw [schedule];exact ⟨hi.1,hy.1⟩,List.forall_mem_cons.mpr ⟨hi.2,hy.2⟩⟩,
      by rw [factor]⟩

def missing (a : H → Path) (w : Path) (R : Ranks H) (s : ℕ) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d => decide (deficit a w R s d)
theorem block (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val)) :
    let ds := missing a w R s
    let A := busy a w s
    Pays (fun ys => schedule s q z ds A ys ∧ ∀ xs ∈ ys, occurs s a w xs)
      (factor s q z ds A) := by
  have h : ([0,1,2,3] : List (Fin 4)).Pairwise (fun i j => i.val < j.val) := by decide
  have f (i) (hi : i ∈ missing a w R s) : deficit a w R s i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  exact gatherRows hs hq v _ (h.filter _) _ (fun i hi => (e i).resolve_right (f i hi)) f
    (fun _ _ _ hj => Or.inl (mem_filter.mp hj).2)
#print axioms block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

