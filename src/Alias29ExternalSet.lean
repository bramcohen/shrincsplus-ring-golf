import Alias29ExternalBound
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Distinct
def members {n : ℕ} (b : Bucket n) : Set Ticket := Set.range b
theorem eq_members {n m : ℕ} (h : n = m) (b : Bucket n) :
    members (Equiv.cast (congrArg Bucket h) b) = members b := by subst m; rfl

theorem member_append {n : ℕ} (b : Bucket n) (x : Ticket) :
    members (Batch.append n (b,x)) = insert x (members b) := by
  ext y
  change (∃ i : Fin (n+1), Fin.snoc (α:=fun _ => Ticket) b x i = y) ↔ y=x ∨ ∃ i, b i = y
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left; exact Fin.snoc_last _ _
    · right;exact ⟨j,by simp⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨Fin.last n,Fin.snoc_last _ _⟩
    · exact ⟨i.castSucc,Fin.snoc_castSucc _ _ _⟩

theorem member_insert {J : Type} [DecidableEq J] (c : J → ℕ) (H : Body c) (i j : J) (x : Ticket) :
    members (insertAt c i H x j) = if j=i then insert x (members (H j)) else members (H j) := by
  have e := (after c i).apply_symm_apply ((before c i (H,x)).1,Batch.append (c i) (before c i (H,x)).2)
  change after c i (insertAt c i H x) = _ at e
  by_cases h : j=i
  · subst j
    rw [if_pos rfl]
    have u := congrArg Prod.snd e
    change Equiv.cast (congrArg Bucket (show tick c i i = c i+1 by simp [tick]))
      (insertAt c i H x i) = Batch.append (c i) (H i,x) at u
    exact (eq_members (show tick c i i = c i+1 by simp [tick]) _).symm.trans ((congrArg members u).trans (member_append _ _))
  · rw [if_neg h]
    have u := congrFun (congrArg Prod.fst e) ⟨j,h⟩
    change Equiv.cast (congrArg Bucket (show tick c i j = c j by simp [tick,Ne.symm h]))
      (insertAt c i H x j) = H j at u
    exact (eq_members (show tick c i j = c j by simp [tick, Ne.symm h]) _).symm.trans (congrArg members u)

def gathered (xs : List Answer) (j : Place) : Set Ticket := {b | ∃ x ∈ xs, read x = (j,b)}
theorem collect_set (j : Place) (f : Set Ticket → ℚ) (xs : List Answer)
    (c : Place → ℕ) (H : Body c) :
    collect (fun _ h => f (members (h j))) xs c H = f (members (H j) ∪ gathered xs j) := by
  induction xs generalizing c with
  | nil => simp [collect,gathered]
  | cons x xs ih =>
    rw [collect,ih,member_insert]
    apply congrArg f
    ext y
    simp only [Set.mem_union,gathered,Set.mem_ofPred_eq,List.mem_cons,Prod.ext_iff]
    split <;> grind
theorem collect_start (j : Place) (f : Set Ticket → ℚ) (xs : List Answer) :
    collect (fun _ h => f (members (h j))) xs (fun _ => 0) default = f (gathered xs j) := by
  rw [collect_set]
  have e : ∀ b : Bucket 0, members b = ∅ := by intro b;ext x;simp [members]
  rw [e,Set.empty_union]
#print axioms collect_start
end
end Short2755.Primary.RootGame.Alias29.External
