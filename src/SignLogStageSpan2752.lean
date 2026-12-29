import SignLogPrefix2752
import SignRowsStages2752
import Uniform2752KeyTreeSep

/-! Each call belongs to a stage at or above the stopping stage. The static guard also excludes every salt-message query, including on inconsistent branches. -/
namespace Uniform2752.GiveUp.Phys.LogPrefix
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg
open Uniform2752.SignRows (idx Stages)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_pure footprint_of_qall)
attribute [local semireducible] QAll

variable {O Out : Type}
def level : Stage ⊕ Out → ℕ
  | .inl st => idx st
  | .inr _ => 0
def Span (P : ℕ → Query → Prop) (k : ℕ) (u : OracleComp HashSpec (Stage ⊕ Out)) : Prop :=
  ∀ h : Hash, level (evalWithAnswerFn h u) ≤ k ∧
    ∀ q ∈ Asked.calls h u, ∃ j, level (evalWithAnswerFn h u) ≤ j ∧ j ≤ 3 ∧ P j q

variable {P : ℕ → Query → Prop} {k : ℕ}
theorem span_pure (a : Stage ⊕ Out) (ok : level a ≤ k) :
    Span P k (pure a) := by
  intro h
  exact ⟨ok, fun _ hq => False.elim (List.not_mem_nil hq)⟩
theorem span_bind {α : Type} (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec (Stage ⊕ Out)) {j : ℕ} (lo : j ≤ k) (hi : j ≤ 3)
    (legal : ∀ h q, q ∈ Asked.calls h p → P j q)
    (next : ∀ a, Span P j (f a)) : Span P k (p >>= f) := by
  intro h
  obtain ⟨low, tail⟩ := next (evalWithAnswerFn h p) h
  rw [evalWithAnswerFn_bind, Asked.calls_bind]
  refine ⟨low.trans lo, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hp | hf
  · exact ⟨j, low, hi, legal h q hp⟩
  · exact tail q hf

theorem calls_allowed {α : Type} {p : OracleComp HashSpec α} {A : Query → Prop}
    (g : QAll A p) (h : Hash) (q : Query) (hq : q ∈ Asked.calls h p) : A q :=
  footprint_of_qall A p g q (Asked.calls_subset_footprint h p q hq)

theorem qall_weaken {α : Type} {p : OracleComp HashSpec α} {A B : Query → Prop}
    (e : ∀ q, A q → B q) (ok : QAll A p) : QAll B p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q f ih =>
    change A q ∧ ∀ v, QAll A (f v) at ok
    exact ⟨e q ok.1, fun v => ih v (ok.2 v)⟩

structure Guarded (P : ℕ → Digest.Place → Query → Prop)
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  g3 : ∀ r a p, QAll (P 3 p) ((S r a).s3 p)
  g2 : ∀ r a p o, QAll (P 2 p) ((S r a).s2 p o)
  g1 : ∀ r a p o, QAll (P 1 p) ((S r a).s1 p o)
  g0 : ∀ r a p o, QAll (P 0 p) ((S r a).s0 p o)

variable {G : ℕ → Digest.Place → Query → Prop} {S : Salt → BitVec 256 → Stages O Out}

theorem Guarded.span (g : Guarded G S) (r : Salt) (a : BitVec 256) (p : Digest.Place) :
    Span (fun j => G j p) 3 ((S r a).compose p) := by
  unfold Stages.compose
  refine span_bind _ _ (j := 3) le_rfl le_rfl (calls_allowed (g.g3 r a p)) ?_
  intro u
  split
  · refine span_bind _ _ (j := 2) (by decide) (by decide) (calls_allowed (g.g2 r a p _)) ?_
    intro v
    split
    · refine span_bind _ _ (j := 1) (by decide) (by decide) (calls_allowed (g.g1 r a p _)) ?_
      intro w
      split
      · refine span_bind _ _ (j := 0) (by decide) (by decide) (calls_allowed (g.g0 r a p _)) ?_
        intro t
        apply span_pure
        cases t.2 <;> exact le_rfl
      · exact span_pure _ le_rfl
    · exact span_pure _ le_rfl
  · exact span_pure _ le_rfl

theorem Guarded.all (g : Guarded G S) (r : Salt) (a : BitVec 256) (p : Digest.Place)
    {A : Query → Prop} (adm : ∀ j, j ≤ 3 → ∀ q, G j p q → A q) :
    QAll A ((S r a).compose p) := by
  unfold Stages.compose
  refine qall_bind _ _ _ (qall_weaken (adm 3 le_rfl) (g.g3 r a p)) ?_
  intro u
  split
  · refine qall_bind _ _ _ (qall_weaken (adm 2 (by decide)) (g.g2 r a p _)) ?_
    intro v
    split
    · refine qall_bind _ _ _ (qall_weaken (adm 1 (by decide)) (g.g1 r a p _)) ?_
      intro w
      split
      · exact qall_bind _ _ _ (qall_weaken (adm 0 (by decide)) (g.g0 r a p _))
          (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

#print axioms span_pure
#print axioms span_bind
#print axioms calls_allowed
#print axioms qall_weaken
#print axioms Guarded.span
#print axioms Guarded.all
end
end Uniform2752.GiveUp.Phys.LogPrefix
