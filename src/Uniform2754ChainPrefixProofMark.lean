import Uniform2754ChainPrefixProofMixed
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window} {r : Fin n → Choice}

def best : Marks (Fin n) := fun r j => decide (four r j ∨ (¬has r 4 ∧ two r j))
def codeOf (r : Fin n → Choice) := if has r 4 then 2 else if has r 2 then 1 else 0

theorem safeBest : safe (best (n:=n)) := by
  intro a j
  refine ⟨(allPaid (a j)).1,?_⟩
  intro h p
  exact decide_eq_true (Or.inl ⟨h,fun k _ => by simp [edge,p]⟩)

theorem one (u : ∀ j k, four r j → four r k → j=k) (j k : Fin n)
    (m : premium (r j).radius (best r j) ≠ 1)
    (l : premium (r k).radius (best r k) ≠ 1) : j=k := by
  have a : best r j=true := by by_contra z;simp [premium,z] at m
  have c : best r k=true := by by_contra z;simp [premium,z] at l
  rcases of_decide_eq_true a with x|⟨x,s⟩ <;>
    rcases of_decide_eq_true c with y|⟨y,t⟩
  · exact u _ _ x y
  · exact (y ⟨j,x.1⟩).elim
  · exact (x ⟨k,y.1⟩).elim
  · exact uniqueTwo r j k s t

theorem carryBest (prior : Unique b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Unique (b+1) (afterwards b g best r) := by
  have h := prior.1
  suffices p : ∀ j k, ageAt (b+1) (afterwards b g best r j) < 4 →
      ageAt (b+1) (afterwards b g best r j) = ageAt (b+1) (afterwards b g best r k) →
      badge (afterwards b g best r j) ≠ 1 → badge (afterwards b g best r k) ≠ 1 → j=k by
    exact ⟨⟨fun j => legalAfter (h.1 j) _ _, fun j k a b c e =>
      p j k a b c (fun z => c (e.trans z))⟩,p⟩
  intro j k e q m t'
  simp only [afterwards,newAge (h.1 _) (l _)] at e q
  simp only [afterwards,Status.after] at m t'
  have v (i) (x : (r i).shape=.dark) : 0 < ageAt b (g i) := by
    have vt := (legalAge (h.1 i)).1
    have := l i x
    exact Nat.pos_of_ne_zero (fun d => Bool.false_ne_true (this.symm.trans (vt.mp d)))
  by_cases a : (r j).shape=.dark <;> by_cases c : (r k).shape=.dark <;>
    by_cases d : ((r j).shape.atSlot 3).live=true <;> by_cases t : ((r k).shape.atSlot 3).live=true <;>
    simp only [a,c,d,t,if_true,if_false,Bool.false_eq_true] at e q m t' <;> first
    | exact one u j k m t'
    | exact prior.2 j k (by omega) (by omega) m t'
    | exact (m rfl).elim
    | exact (t' rfl).elim
    | have := v j (by assumption);omega
    | have := v k (by assumption);omega
    | omega

theorem bestCap (r : Fin n → Choice) (j : Fin n) :
    premium (r j).radius (best r j) ≤ budget (codeOf r) := by
  by_cases a : has r 4
  · have e := (allPaid (r j)).1
    simp [codeOf,a,premium,budget]
    split <;> omega
  by_cases f : four r j
  · exact (a ⟨j,f.1⟩).elim
  by_cases s : two r j
  · have c := isTwo r j s
    have z : has r 2 := ⟨j,c⟩
    simp [codeOf,a,z,best,s,premium,budget,c]
  simp [codeOf,a,best,f,s,premium,budget];split_ifs <;> omega

#print axioms carryBest
#print axioms bestCap
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
