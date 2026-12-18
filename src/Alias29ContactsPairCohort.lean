import Alias29ContactsPairBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
variable {H : Type} {b : ℕ} {g : H → Status} {r : H → Choice}
def ageAt (b : ℕ) : Status → ℕ
  | .centered => 0
  | .pending => 4
  | .released a _ _ _ => min 4 (b-a)
def badge : Status → ℕ
  | .released _ _ rad mark => premium rad mark
  | _ => 1
def Legal (b : ℕ) (s : Status) :=
  match s with
  | .released a _ rad _ => a<b ∧ (rad=1 ∨ rad=2 ∨ rad=4)
  | _ => True
def Restrict (b : ℕ) (g : H → Status) :=
  (∀ j, Legal b (g j)) ∧
  ∀ j k, ageAt b (g j) < 4 → ageAt b (g j) = ageAt b (g k) →
    badge (g j) ≠ 1 → badge (g j) = badge (g k) → j=k

theorem legalAge {s : Status} (h : Legal b s) :
    (ageAt b s=0 ↔ s.live=true) ∧ (badge s=1 ∨ badge s=2 ∨ badge s=4) := by
  cases s with
  | released a i rad d =>
    simp only [ageAt,badge,premium,Legal,Status.live] at *
    split <;> simp <;> omega
  | _ => simp [badge,ageAt,Status.live]

theorem legalAfter {s : Status} (h : Legal b s) (y : Choice) (t : Bool) :
    Legal (b+1) (s.after b y t) := by
  rw [Status.after]
  split_ifs
  · cases s <;> simp [Legal] at *;omega
  · trivial
  exact ⟨by omega,(allPaid y).1⟩

theorem newAge {s : Status} {y : Choice} (h : Legal b s)
    (v : y.shape=.dark → s.live=false) (t : Bool) :
    ageAt (b+1) (s.after b y t) =
      if y.shape=.dark then min 4 (ageAt b s+1)
      else if (y.shape.atSlot 3).live then 0 else 1 := by
  rw [Status.after]
  split_ifs
  · rename_i e
    have := v e
    cases s <;> simp [ageAt,Status.live,Legal] at *;omega
  · rfl
  simp [ageAt]

theorem uniqueTag (h : ∀ j k, four r j → four r k → j=k)
    (j k : H) (v : premium (r j).radius (defer r j) ≠ 1)
    (t : premium (r j).radius (defer r j)=premium (r k).radius (defer r k)) : j=k := by
  have p : defer r j=true := by by_contra z;simp [premium,z] at v
  have q : defer r k=true := by by_contra z;apply v;rw [t];simp [premium,z]
  simp only [premium,p,q,if_true] at t
  rcases of_decide_eq_true p with a|a <;> rcases of_decide_eq_true q with c|c
  · exact h _ _ a c
  · have := a.1;have := isTwo r _ c;omega
  · have := c.1;have := isTwo r _ a;omega
  exact uniqueTwo r j k a c

theorem noIdle {s : Status} {u : ℕ} {f : Fin 4 → Bool} {l : Role} {y : Choice}
    (h : y ∈ offers s u b f l) (m : y.shape=.dark) : s.live=false := by
  by_contra n
  have v := Bool.eq_true_of_not_eq_false n
  cases l with
  | some x => simp [offers,v] at h
  | none =>
    simp [offers,menu,v,rootRuns] at h
    obtain ⟨i,_,rfl⟩ := h
    contradiction

theorem persist (h : Restrict b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Restrict (b+1) (afterwards b g defer r) := by
  refine ⟨fun j => legalAfter (h.1 j) _ _,?_⟩
  intro j k e q m n
  simp only [afterwards,newAge (h.1 _) (l _)] at e q
  simp only [afterwards,Status.after] at m n
  have v (i) (x : (r i).shape=.dark) : 0 < ageAt b (g i) := by
    have v := (legalAge (h.1 i)).1
    have := l i x
    exact Nat.pos_of_ne_zero (fun d => Bool.false_ne_true (this.symm.trans (v.mp d)))
  by_cases a : (r j).shape=.dark <;> by_cases c : (r k).shape=.dark <;>
    by_cases d : ((r j).shape.atSlot 3).live=true <;> by_cases t : ((r k).shape.atSlot 3).live=true <;>
    simp only [a,c,d,t,if_true,if_false,Bool.false_eq_true] at e q m n <;> first
    | exact uniqueTag u j k m n
    | exact h.2 j k (by omega) (by omega) m n
    | exact (m rfl).elim
    | have := v j (by assumption);omega
    | have := v k (by assumption);omega
    | omega
#print axioms persist
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
