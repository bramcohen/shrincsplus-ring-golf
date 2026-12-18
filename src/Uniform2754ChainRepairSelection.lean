import Uniform2754ChainRepairQuota
import Uniform2754ChainRepairPays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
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

#print axioms select
#print axioms chooseRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

