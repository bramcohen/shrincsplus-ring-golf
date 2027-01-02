import Alias29WeightedSelection
import Uniform2754ChainRepairQuota
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {α β γ : Type}
def Pays (p : α → Prop) (f : α → ℚ) : Prop :=
  ∃ S : Finset α, (∀ i ∈ S, p i ∧ 0 ≤ f i) ∧ 1 ≤ ∑ i ∈ S,f i

theorem single {p : α → Prop} {f : α → ℚ} (i : α) (h : p i) (e : f i = 1) :
    Pays p f := by
  refine ⟨{i},?_,by simp [e]⟩
  simpa [e] using h

theorem combine [DecidableEq β] {p : β → Prop} {f : β → ℚ} {r : α → Prop} {g : α → ℚ}
    {t : α → γ → Prop} {u : α → γ → ℚ}
    (a : Pays r g) (b : ∀ i,r i → Pays (t i) (u i))
    (join : α → γ → β) (inj : Function.Injective (fun x : Σ _ : α,γ => join x.1 x.2))
    (valid : ∀ i j,r i → t i j → p (join i j) ∧ f (join i j)=g i * u i j) :
    Pays p f := by
  obtain ⟨S,h,l⟩ := a
  choose! T m k using fun i hi => b i (h i hi).1
  let F := fun x : Σ _ : α,γ => join x.1 x.2
  refine ⟨(S.sigma T).image F,?_,?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,b,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_sigma.mp b
    obtain ⟨hp,he⟩ := valid i j (h i hi).1 (m i hi j hj).1
    exact ⟨hp,he.symm ▸ mul_nonneg (h i hi).2 (m i hi j hj).2⟩
  rw [sum_image inj.injOn,sum_sigma]
  refine l.trans (sum_le_sum ?_)
  intro i hi
  calc
    g i ≤ g i * ∑ j ∈ T i,u i j := le_mul_of_one_le_right (h i hi).2 (k i hi)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => (valid i j (h i hi).1 (m i hi j hj).1).2.symm
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [DecidableEq H]
abbrev Row (H : Type) := List (H × Ticket)

def weight (J : ℕ) : ℕ → Row H → ℚ
  | _,[] => 1
  | g,(_,t)::xs =>
    if t.j=0 then 1 else min 1 ((t.credit J:ℚ)/g) * weight J (g-t.credit J) xs

def allowed (s : ℕ) (d : Fin 4) : ℕ → ℕ → Finset H → Row H → Prop
  | r,g,_,[] => g=0 ∨ r=0
  | 0,_,_,_::_ => False
  | r+1,g,A,(i,t)::xs => 0 < g ∧ i ∉ A ∧ legal s d t ∧ t.j ≠ 0 ∧
      allowed s d r (g-t.credit (cut s d)) (insert i A) xs

def occurs (s : ℕ) (a : H → Path) (w : Path) (xs : Row H) :=
  ∀ x ∈ xs,x.2.keeps s (a x.1) w

variable {s : ℕ} {d : Fin 4} {a : H → Path} {w : Path}
theorem select (r g : ℕ) (A V : Finset H) (t : H → Ticket)
    (dis : Disjoint A V) (b : g ≤ ∑ i ∈ V,(t i).credit (cut s d))
    (real : ∀ i ∈ V,legal s d (t i) ∧ (t i).keeps s (a i) w)
    (nz : ∀ i ∈ V,(t i).j ≠ 0) :
    Pays (fun xs => allowed s d r g A xs ∧ occurs s a w xs) (weight (cut s d) g) := by
  induction r generalizing g A V with
  | zero => exact single [] (by simp [allowed,occurs]) (by simp [weight])
  | succ r ih =>
    by_cases g0 : g=0
    · exact single [] (by simp [allowed,occurs,g0]) (by simp [weight])
    let J := cut s d
    have p : Pays (fun i => i ∈ V) (fun i => min 1 (((t i).credit J : ℚ) / g)) := by
      refine ⟨V,fun i hi => ⟨hi,le_min zero_le_one (by positivity)⟩,?_⟩
      apply Selection.fractional
      · exact_mod_cast Nat.pos_of_ne_zero g0
      · exact fun _ _ => by positivity
      exact_mod_cast b
    have next (i) (hi : i ∈ V) :
        Pays (fun xs => allowed s d r (g-(t i).credit J) (insert i A) xs ∧ occurs s a w xs)
          (weight J (g-(t i).credit J)) := by
      refine ih _ _ (V.erase i) ?_ ?_ (fun j hj => real j (mem_of_mem_erase hj))
        (fun j hj => nz j (mem_of_mem_erase hj))
      · rw [disjoint_insert_left]
        exact ⟨notMem_erase _ _,disjoint_of_subset_right (erase_subset ..) dis⟩
      rw [← sum_erase_add _ _ hi] at b
      exact Nat.sub_le_iff_le_add.mpr b
    refine combine p next (fun i xs => (i,t i)::xs) ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      simp at h
      rcases h with ⟨⟨rfl,_⟩,rfl⟩
      rfl
    intro i xs hi he
    refine ⟨⟨?_,?_⟩,by rw [weight,if_neg (nz i hi)]⟩
    · rw [allowed]
      exact ⟨Nat.pos_of_ne_zero g0,disjoint_right.mp dis hi,(real i hi).1,nz i hi,he.1⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (real i hi).2
    exact he.2 x hx

def request (s : ℕ) (d : Fin 4) (g : ℕ) (A : Finset H) (xs : Row H) :=
  allowed s d 2 g A xs ∨
    (0 < g ∧ ∃ i t, xs=[(i,t)] ∧ i ∉ A ∧ legal s d t ∧ t.j=0)

theorem chooseRow [Fintype H] {R : Ranks H} {q z : ℕ}
    (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,exposed (a i) w s d) :
    Pays (fun xs => request s d (quota s q z d A.card) A xs ∧ occurs s a w xs)
      (weight (cut s d) (quota s q z d A.card)) := by
  obtain ⟨V,t,dis,h,p⟩ := supply hs hq v e free A paid
  by_cases g0 : quota s q z d A.card=0
  · exact single [] ⟨Or.inl (by simp [allowed,g0]),by simp [occurs]⟩ (by simp [weight])
  by_cases y : ∃ i ∈ V, (t i).j=0
  · obtain ⟨i,hi,hj⟩ := y
    exact single [(i,t i)] ⟨Or.inr ⟨Nat.pos_of_ne_zero g0,i,t i,rfl,disjoint_right.mp dis hi,
      (p i hi).1,hj⟩,by simpa [occurs] using (p i hi).2⟩ (by simp [weight,hj])
  push Not at y
  obtain ⟨S,r,u⟩ := select 2 _ _ _ _ dis h p y
  exact ⟨S,fun i hi => ⟨⟨Or.inl (r i hi).1.1,(r i hi).1.2⟩,(r i hi).2⟩,u⟩
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
