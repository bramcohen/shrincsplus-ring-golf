import SignTargetStages2752
import Uniform2752KeyTreeSep

/-! Direct flags, carries and all-answers query predicates for the target program.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.SignRows (AddressStages Stages Shares)
open Uniform2752.Digest (Place)
open Uniform2752.KeyTreeSep (QAll qall_pure qall_bind)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
attribute [local semireducible] QAll

variable (v : MachineState)

theorem compose (sa : Salt) (a : BitVec 256) (p : Place) :
    visit v sa a p = (S v sa a).compose p := rfl

theorem ok3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 3 p q) (h : Hash) :
    (evalWithAnswerFn h ((S v sa a).s3 p)).2.1 =
    (evalWithAnswerFn h ((S v sb b).s3 q)).2.1 := by
  change p.2.2.2 = q.2.2.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem ok2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S v sa a).s2 p o)).2.1 =
    (evalWithAnswerFn h ((S v sb b).s2 q o)).2.1 := by
  change p.2.2 = q.2.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem ok1 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S v sa a).s1 p o)).2.1 =
    (evalWithAnswerFn h ((S v sb b).s1 q o)).2.1 := by
  change p.2 = q.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem carry3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) :
    (evalWithAnswerFn h ((S v sa a).s3 p)).2.2 =
    (evalWithAnswerFn h ((S v sb b).s3 q)).2.2 := by
  change p.2.2 = q.2.2 at e
  simp only [S, AddressStages.S, e]

theorem carry2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S v sa a).s2 p o)).2.2 =
    (evalWithAnswerFn h ((S v sb b).s2 q o)).2.2 := by
  change p.2 = q.2 at e
  simp only [S, AddressStages.S, e]

theorem record_all {α : Type} {P : Query → Prop} {p : OracleComp HashSpec α}
    (ok : QAll P p) (g : Hash) : QAll P (Uniform2752.SignRows.Record.run p g) := by
  induction p using OracleComp.inductionOn generalizing g with
  | pure x => trivial
  | query_bind q k ih =>
    change P q ∧ ∀ a, QAll P (k a) at ok
    change P q ∧ ∀ a, QAll P (Uniform2752.SignRows.Record.run (k a) (Function.update g q a))
    exact ⟨ok.1, fun a => by apply ih a; exact ok.2 a⟩

theorem selected_all {P : Query → Prop} {L : Type}
    (f : L → OracleComp HashSpec (MachineState × ExecCost)) (base i : L) (l : Attached.Layer)
    (ok : QAll P (f base)) : QAll P (AddressStages.selectLeaf (fromLeaf f base l) i) := by
  unfold AddressStages.selectLeaf fromLeaf
  apply qall_bind
  · exact qall_bind P _ _ (record_all ok _) (fun _ => qall_pure _ _)
  · exact fun _ => qall_pure _ _

variable {v} {sa : Salt} {a : BitVec 256} {p : Place} {P : Query → Prop}

structure AllAt (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place)
    (P : Query → Prop) : Prop where
  top : QAll P (run v .ht2 0 (0,0,0,p.2.2.2))
  middle : ∀ o, QAll P (run v .ht1 o (0,0,p.2.2))
  bottom : ∀ o, QAll P (run v .ht0 o (0,p.2))
  last : ∀ o, QAll P (owner v sa a p o)

theorem AllAt.third (w : AllAt v sa a p P) : QAll P ((S v sa a).s3 p) :=
  selected_all (fun c => run v .ht2 0 (0,0,c,p.2.2.2)) 0 p.2.2.1 .ht2 w.top

theorem AllAt.second (w : AllAt v sa a p P) (o : ℕ) : QAll P ((S v sa a).s2 p o) :=
  selected_all (fun b => run v .ht1 o (0,b,p.2.2)) 0 p.2.1 .ht1 (w.middle o)

theorem AllAt.first (w : AllAt v sa a p P) (o : ℕ) : QAll P ((S v sa a).s1 p o) :=
  selected_all (fun i => run v .ht0 o (i,p.2)) 0 p.1 .ht0 (w.bottom o)

theorem AllAt.owner (w : AllAt v sa a p P) (o : ℕ) : QAll P ((S v sa a).s0 p o) :=
  w.last o

theorem AllAt.full (w : AllAt v sa a p P) : QAll P (visit v sa a p) := by
  unfold visit Stages.compose
  refine qall_bind _ _ _ w.third ?_
  intro r3
  split
  · refine qall_bind _ _ _ (w.second _) ?_
    intro r2
    split
    · refine qall_bind _ _ _ (w.first _) ?_
      intro r1
      split
      · exact qall_bind _ _ _ (w.owner _) (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

end
end Alias29.U2752.Signer.Scan.TargetStages
