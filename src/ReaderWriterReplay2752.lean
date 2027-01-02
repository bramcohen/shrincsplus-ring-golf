import ReaderWriterMiss2752
import SignRowsReplay2752

/-! At a fixed destination only the owner presence comparison is
additional to upper replay. See R9aWriter2752.md, final section. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages Shares shares_up)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (ReplayFacts failed)
open Uniform2754.Calls.Digest (Stage)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

namespace Replay
variable {O Out : Type} {D : Finset Query} {s : MachineState}
  {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
  {S : Salt → BitVec 256 → Stages O Out} {C : Set D} {R : ℕ → Place → Set D}
  {h : Hash} {retained : Place → Bool}

def Passed (A : Stages O Out) (h : Hash) (p : Place) : Prop :=
  (A.r3 h p).2.1 = true ∧ (A.r2 h p).2.1 = true ∧ (A.r1 h p).2.1 = true

def Owner (S : Salt → BitVec 256 → Stages O Out) (h : Hash)
    (retained : Place → Bool) : Prop :=
  ∀ v, retained v = true → ∀ t b u y, Passed (S t b) h v → Passed (S u y) h v →
    ((S t b).r0 h v).2.isSome = true → ((S u y).r0 h v).2.isSome = true

theorem success {A : Stages O Out} {v : Place} {o : Out}
    (good : A.outcome h v = Sum.inr o) : Passed A h v ∧ (A.r0 h v).2.isSome = true := by
  unfold Stages.outcome at good
  by_cases h3 : (A.r3 h v).2.1 = true
  · rw [if_pos h3] at good
    by_cases h2 : (A.r2 h v).2.1 = true
    · rw [if_pos h2] at good
      by_cases h1 : (A.r1 h v).2.1 = true
      · rw [if_pos h1] at good
        refine ⟨⟨h3,h2,h1⟩,?_⟩
        cases e : (A.r0 h v).2 with
        | none => rw [e] at good; cases good
        | some _ => rfl
      · rw [if_neg h1] at good; cases good
    · rw [if_neg h2] at good; cases good
  · rw [if_neg h3] at good; cases good

theorem conflict (rf : ReplayFacts s visit S C R) (owner : Owner S h retained)
    {u t : Salt} {y b : BitVec 256} {p v : Place} {o : Out} {f : Stage}
    (live : retained v = true) (fail : (S u y).outcome h p = Sum.inl f)
    (good : (S t b).outcome h v = Sum.inr o) (same : addrEq f v p) : False := by
  obtain ⟨pass,present⟩ := success good
  obtain ⟨g3,g2,g1⟩ := pass
  cases f with
  | third =>
    have no := (failed fail).1 rfl
    exact Bool.false_ne_true (no.symm.trans ((rf.ok3 t b u y v p same h).symm.trans g3))
  | second =>
    have no := ((failed fail).2.1 rfl).2
    unfold Stages.r2 Stages.r3 at g2
    rw [rf.carry3 t b u y v p same h,rf.ok2 t b u y v p same h] at g2
    exact Bool.false_ne_true (no.symm.trans g2)
  | first =>
    have no := ((failed fail).2.2 rfl).2.2
    have higher : Shares 2 v p := shares_up (k := 1) same (by decide)
    unfold Stages.r1 Stages.r2 Stages.r3 at g1
    rw [rf.carry3 t b u y v p higher h,rf.carry2 t b u y v p same h,
      rf.ok1 t b u y v p same h] at g1
    exact Bool.false_ne_true (no.symm.trans g1)
  | owner =>
    change v = p at same
    subst v
    obtain ⟨h3,h2,h1⟩ := (S u y).passed fail
    have ok : Passed (S u y) h p := ⟨h3 (by decide),h2 (by decide),h1 (by decide)⟩
    have someValue := owner p live t b u y ⟨g3,g2,g1⟩ ok present
    obtain ⟨a3,a2,a1⟩ := ok
    unfold Stages.outcome at fail
    rw [if_pos a3,if_pos a2,if_pos a1] at fail
    cases e : ((S u y).r0 h p).2 with
    | none => rw [e] at someValue; cases someValue
    | some _ => rw [e] at fail; cases fail

def plan (mark : Mark) (word : ℕ → BitVec 256) (sa : ℕ → Salt)
    (rf : ReplayFacts s visit S C R) (owner : Owner S h retained)
    (positive : ∀ v, retained v = true → ∃ t b o, evalWithAnswerFn h (visit t b v) = Sum.inr o) :
    Plan where
  mark := mark
  word := word
  retained := retained
  failed i f := ∃ p, pick mark (word i) = some p ∧
    evalWithAnswerFn h (visit (sa i) (word i) p) = Sum.inl f
  excludes := by
    rintro i p f hit ⟨p',other,stop⟩ v same
    have eq := Option.some.inj (other.symm.trans hit)
    subst p'
    cases live : retained v with
    | false => rfl
    | true =>
      obtain ⟨t,b,o,good⟩ := positive v live
      rw [rf.compose,Stages.compose_eval] at stop good
      exact (conflict rf owner live stop good same).elim

#print axioms success
#print axioms conflict
#print axioms plan
end Replay
end
end Alias29.U2752.SignerLog.Reader
