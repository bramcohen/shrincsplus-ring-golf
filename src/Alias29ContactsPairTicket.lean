import Alias29ContactsPairRequire
import Alias29ContactsOccurrence
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10500

def branch (seen : Bool) : Occurrence := fun k n a x =>
  shallow k n a x ∨ (seen=true ∧ ordinaryEvent k a x)

variable (k : Fin 3) {n : ℕ} (a : Bucket n) (x : Ticket)
def HPath := routeOf k ∘ (drawAll k (Fin n) a).1
def target := routeOf k (draw k x).1
def trials := ((drawAll k (Fin n) a).2.1,(draw k x).2.1)

theorem branchPrice (seen : Bool) (n : ℕ) :
    occurrenceCost (branch seen) k n =
      occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) := by
  have split (b : Bucket n) (z : Ticket) :
      Masks.ind (branch true k n b z) =
        Masks.ind (shallow k n b z) + Masks.ind (directHit k n b z) := by
    have e : shallow k n b z → ¬ordinaryEvent k b z := by
      rintro ⟨_,⟨i,h,p⟩,_⟩ j;exact p (j.1 i h)
    by_cases f : shallow k n b z
    · simp [Masks.ind,branch,directHit,f,e f]
    by_cases t : ordinaryEvent k b z <;> simp [Masks.ind,branch,directHit,f,t]
  cases seen
  · simp only [occurrenceCost,branch,Bool.false_eq_true,false_and,or_false,if_false,add_zero]
  simp only [occurrenceCost,split,avgPlus,mul_add,if_true]

theorem trialEq {t : ℕ} (h : t<44) :
    covered (target k x) (HPath k a) (trials k a x) t ↔
      Direct (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) t :=
  ordinarySame k a x t h

theorem fromImmediate {t : ℕ} (h : t<44)
    (fail : ¬covered (target k x) (HPath k a) (trials k a x) t)
    (e : Immediate (Event.tapes k a) (Event.path k x) t) :
    supply (target k x) (HPath k a) (t+1) := by
  obtain ⟨f,_,g⟩ := pairAssignments (mt (trialEq k a x h).mpr fail) e
  intro o
  refine ⟨f o,?_⟩
  change (routeOf k (draw k (a (f o))).1).site (t+1)=
    pairSite ((routeOf k (draw k x).1).site (t+1)) ((routeOf k (draw k x).1).dir (t+1-1)) o
  rw [Nat.add_sub_cancel,drawSite k _ _ h,drawSite k _ _ h,sameDir k _ _ h]
  exact g o

theorem branchImplies {seen : Bool} (h : branch seen k n a x) :
    Need (target k x) (HPath k a) (trials k a x) 0 false seen ∧
      Guard (Event.terminal k ∘ a) (Event.terminal k x) := by
  rcases h with ⟨u,⟨t,l,m⟩,g⟩|⟨v,q⟩
  · refine ⟨⟨by simp,?_,Or.inr ⟨t,Nat.zero_le _,l,mt (trialEq k a x l).mp m⟩⟩,u.2⟩
    intro i _ hi
    by_cases e : covered (target k x) (HPath k a) (trials k a x) i
    · exact Or.inl e
    exact Or.inr (fromImmediate k a x hi e ((g _ hi).resolve_left (mt (trialEq k a x hi).mpr e)))
  exact ⟨⟨by simp,fun i _ hi => Or.inl ((trialEq k a x hi).mpr (q.1 i hi)),Or.inl v⟩,q.2⟩

#print axioms branchPrice
#print axioms branchImplies
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
