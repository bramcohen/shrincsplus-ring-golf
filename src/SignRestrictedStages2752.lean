import SignTargetDirect2752
import SignTargetRegions2752
import Uniform2752AskedReads

/-! Restrict the stage model by the current address before selecting a leaf.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages Stages Shares)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_pure)
open Uniform2752.Asked (calls)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local semireducible] QAll

def permitted (u : Addr) (q : Query) : Prop :=
  unpackWord q.2 0 ≠ 3 ∧ ∀ b, row2752 q = some b → b = u

/-- The interface of a restriction on oracle calls. -/
structure Restriction where
  apply : {α : Type} → (Query → Prop) → OracleComp HashSpec α → OracleComp HashSpec α
  all : ∀ {α : Type} (P : Query → Prop) (p : OracleComp HashSpec α), QAll P (apply P p)
  same : ∀ {α : Type} (P : Query → Prop) (h : Hash) (p : OracleComp HashSpec α),
    (∀ q ∈ calls h p, P q) →
    evalWithAnswerFn h (apply P p) = evalWithAnswerFn h p ∧ calls h (apply P p) = calls h p

namespace Restriction
variable (F : Restriction) (v : MachineState)

def model : AddressStages ℕ Unit where
  ht2 d := F.apply (permitted (.top d)) ((program v).ht2 d)
  ht1 cd o := F.apply (permitted (.suffix cd)) ((program v).ht1 cd o)
  ht0 bcd o := F.apply (permitted (.branch bcd)) ((program v).ht0 bcd o)
  owner sa a p o := F.apply (permitted (.leaf p)) ((program v).owner sa a p o)

def stages := (F.model v).S
def attempt := (F.model v).visit

theorem compose (sa : Salt) (a : BitVec 256) (p : Place) :
    F.attempt v sa a p = (F.stages v sa a).compose p := rfl

theorem ok3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 3 p q) (h : Hash) :
    (evalWithAnswerFn h ((F.stages v sa a).s3 p)).2.1 =
    (evalWithAnswerFn h ((F.stages v sb b).s3 q)).2.1 := by
  change p.2.2.2 = q.2.2.2 at e
  simp only [stages, AddressStages.S, AddressStages.select_eval, e]

theorem ok2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((F.stages v sa a).s2 p o)).2.1 =
    (evalWithAnswerFn h ((F.stages v sb b).s2 q o)).2.1 := by
  change p.2.2 = q.2.2 at e
  simp only [stages, AddressStages.S, AddressStages.select_eval, e]

theorem ok1 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((F.stages v sa a).s1 p o)).2.1 =
    (evalWithAnswerFn h ((F.stages v sb b).s1 q o)).2.1 := by
  change p.2 = q.2 at e
  simp only [stages, AddressStages.S, AddressStages.select_eval, e]

theorem carry3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) :
    (evalWithAnswerFn h ((F.stages v sa a).s3 p)).2.2 =
    (evalWithAnswerFn h ((F.stages v sb b).s3 q)).2.2 := by
  change p.2.2 = q.2.2 at e
  simp only [stages, AddressStages.S, e]

theorem carry2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((F.stages v sa a).s2 p o)).2.2 =
    (evalWithAnswerFn h ((F.stages v sb b).s2 q o)).2.2 := by
  change p.2 = q.2 at e
  simp only [stages, AddressStages.S, e]

theorem mono {α : Type} {p : OracleComp HashSpec α} {P Q : Query → Prop}
    (e : ∀ q, P q → Q q) (ok : QAll P p) : QAll Q p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change P q ∧ ∀ a, QAll P (k a) at ok
    exact ⟨e q ok.1,fun a => ih a (ok.2 a)⟩

theorem selected {L : Type} (u : Addr)
    (p : OracleComp HashSpec (Uniform2752.SignRows.TreeResult L ℕ)) (i : L) :
    QAll (permitted u) (AddressStages.selectLeaf (F.apply (permitted u) p) i) :=
  qall_bind _ _ _ (F.all _ _) (fun _ => qall_pure _ _)

variable (sa : Salt) (a : BitVec 256) (p : Place)

theorem third : QAll (permitted (.top p.2.2.2)) ((F.stages v sa a).s3 p) :=
  F.selected _ ((program v).ht2 p.2.2.2) p.2.2.1

theorem second (o : ℕ) : QAll (permitted (.suffix p.2.2)) ((F.stages v sa a).s2 p o) :=
  F.selected _ ((program v).ht1 p.2.2 o) p.2.1

theorem first (o : ℕ) : QAll (permitted (.branch p.2)) ((F.stages v sa a).s1 p o) :=
  F.selected _ ((program v).ht0 p.2 o) p.1

theorem owner (o : ℕ) : QAll (permitted (.leaf p)) ((F.stages v sa a).s0 p o) :=
  F.all _ ((program v).owner sa a p o)

theorem tags {α : Type} {u : Addr} {x : OracleComp HashSpec α}
    (m : Message) (r : Salt) (ok : QAll (permitted u) x) :
    QAll (fun q => unpackWord q.2 0 ≠ 3 ∨ q = msg r m) x :=
  mono (P := permitted u) (fun _ h => Or.inl h.1) ok

def belongs (p : Place) (q : Query) : Prop :=
  ∀ b, row2752 q = some b → ∃ j : Fin 4, b = addr j.val p

theorem own (j : Fin 4) (q : Query) (ok : permitted (addr j.val p) q) : belongs p q :=
  fun b hb => ⟨j,ok.2 b hb⟩

theorem ownRows : QAll (belongs p) (F.attempt v sa a p) := by
  rw [F.compose]
  unfold Stages.compose
  refine qall_bind _ _ _ (mono (own p 3) (F.third v sa a p)) ?_
  intro r3
  split
  · refine qall_bind _ _ _ (mono (own p 2) (F.second v sa a p _)) ?_
    intro r2
    split
    · refine qall_bind _ _ _ (mono (own p 1) (F.first v sa a p _)) ?_
      intro r1
      split
      · exact qall_bind _ _ _ (mono (own p 0) (F.owner v sa a p _)) (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

end Restriction
end
end Alias29.U2752.Signer.Scan.TargetStages
