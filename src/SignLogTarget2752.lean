import SignLogSegments2752
import SignRestrict2752
import Uniform2752MaskClasses

/-! Fix the key and message before the table. Bind the actual startup on
that table before each segment. See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages Stages Shares)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_pure)
open Uniform2752.Asked (restrict restrict_all)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local semireducible] QAll

def addr : ℕ → Place → Addr
  | 0, p => .leaf p
  | 1, p => .branch p.2
  | 2, p => .suffix p.2.2
  | _, p => .top p.2.2.2

def common (q : Query) := unpackWord q.2 0 ≠ 3 ∧ row2752 q = none
def permitted (u : Addr) (q : Query) :=
  unpackWord q.2 0 ≠ 3 ∧ ∀ b, row2752 q = some b → b = u

variable (sk : SecretKey) (m : Message)

def launch := restrict common (startup sk m)

def segment {α : Type} (u : Addr) (f : MachineState → OracleComp HashSpec α) :=
  launch sk m >>= fun v => restrict (permitted u) (f v)

def model : AddressStages ℕ Unit where
  ht2 d := segment sk m (.top d) fun v => (program v).ht2 d
  ht1 cd o := segment sk m (.suffix cd) fun v => (program v).ht1 cd o
  ht0 bcd o := segment sk m (.branch bcd) fun v => (program v).ht0 bcd o
  owner r a p o := segment sk m (.leaf p) fun v => (program v).owner r a p o

def S := (model sk m).S
def visit := (model sk m).visit

theorem compose (sa : Salt) (a : BitVec 256) (p : Place) :
    visit sk m sa a p = (S sk m sa a).compose p := rfl

theorem ok3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 3 p q) (h : Hash) :
    (evalWithAnswerFn h ((S sk m sa a).s3 p)).2.1 =
    (evalWithAnswerFn h ((S sk m sb b).s3 q)).2.1 := by
  change p.2.2.2 = q.2.2.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem ok2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S sk m sa a).s2 p o)).2.1 =
    (evalWithAnswerFn h ((S sk m sb b).s2 q o)).2.1 := by
  change p.2.2 = q.2.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem ok1 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S sk m sa a).s1 p o)).2.1 =
    (evalWithAnswerFn h ((S sk m sb b).s1 q o)).2.1 := by
  change p.2 = q.2 at e
  simp only [S, AddressStages.S, AddressStages.select_eval, e]

theorem carry3 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 2 p q) (h : Hash) :
    (evalWithAnswerFn h ((S sk m sa a).s3 p)).2.2 =
    (evalWithAnswerFn h ((S sk m sb b).s3 q)).2.2 := by
  change p.2.2 = q.2.2 at e
  simp only [S, AddressStages.S, e]

theorem carry2 (sa : Salt) (a : BitVec 256) (sb : Salt) (b : BitVec 256)
    (p q : Place) (e : Shares 1 p q) (h : Hash) (o : ℕ) :
    (evalWithAnswerFn h ((S sk m sa a).s2 p o)).2.2 =
    (evalWithAnswerFn h ((S sk m sb b).s2 q o)).2.2 := by
  change p.2 = q.2 at e
  simp only [S, AddressStages.S, e]

theorem mono {α : Type} {p : OracleComp HashSpec α} {P Q : Query → Prop}
    (e : ∀ q, P q → Q q) (ok : QAll P p) : QAll Q p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change P q ∧ ∀ a, QAll P (k a) at ok
    exact ⟨e q ok.1,fun a => ih a (ok.2 a)⟩

theorem segment_all {α : Type} (u : Addr) (f : MachineState → OracleComp HashSpec α) :
    QAll (permitted u) (segment sk m u f) := by
  unfold segment
  apply qall_bind
  · refine mono (P := common) ?_ (restrict_all common (startup sk m))
    intro q e
    refine ⟨e.1,?_⟩
    intro b w
    rw [e.2] at w
    cases w
  · exact fun _ => restrict_all _ _

theorem selected {L : Type} (u : Addr)
    (f : MachineState → OracleComp HashSpec (Uniform2752.SignRows.TreeResult L ℕ)) (i : L) :
    QAll (permitted u) (AddressStages.selectLeaf (segment sk m u f) i) :=
  qall_bind _ _ _ (segment_all sk m u f) (fun _ => qall_pure _ _)

variable (r : Salt) (a : BitVec 256) (p : Place)

theorem stage3 : QAll (permitted (.top p.2.2.2)) ((S sk m r a).s3 p) :=
  selected sk m _ (fun v => (program v).ht2 p.2.2.2) p.2.2.1

theorem stage2 (o : ℕ) : QAll (permitted (.suffix p.2.2)) ((S sk m r a).s2 p o) :=
  selected sk m _ (fun v => (program v).ht1 p.2.2 o) p.2.1

theorem stage1 (o : ℕ) : QAll (permitted (.branch p.2)) ((S sk m r a).s1 p o) :=
  selected sk m _ (fun v => (program v).ht0 p.2 o) p.1

theorem stage0 (o : ℕ) : QAll (permitted (.leaf p)) ((S sk m r a).s0 p o) :=
  segment_all sk m _ (fun v => (program v).owner r a p o)

def allowed (m : Message) (r : Salt) (q : Query) :=
  unpackWord q.2 0 ≠ 3 ∨ q = msg r m

theorem tags {α : Type} {u : Addr} {x : OracleComp HashSpec α} (ok : QAll (permitted u) x) :
    QAll (allowed m r) x :=
  mono (P := permitted u) (fun _ h => Or.inl h.1) ok

theorem third : QAll (allowed m r) ((S sk m r a).s3 p) := tags m r (stage3 sk m r a p)
theorem second (o : ℕ) : QAll (allowed m r) ((S sk m r a).s2 p o) :=
  tags m r (stage2 sk m r a p o)
theorem first (o : ℕ) : QAll (allowed m r) ((S sk m r a).s1 p o) :=
  tags m r (stage1 sk m r a p o)
theorem owner_tags (o : ℕ) : QAll (allowed m r) ((S sk m r a).s0 p o) :=
  tags m r (stage0 sk m r a p o)

def belongs (p : Place) (q : Query) : Prop :=
  ∀ b, row2752 q = some b → ∃ j : Fin 4, b = addr j.val p

theorem own (j : Fin 4) (q : Query) (ok : permitted (addr j.val p) q) : belongs p q :=
  fun b hb => ⟨j,ok.2 b hb⟩

theorem ownRows : QAll (belongs p) (visit sk m r a p) := by
  rw [compose]
  unfold Stages.compose
  refine qall_bind _ _ _ (mono (own p 3) (stage3 sk m r a p)) ?_
  intro r3
  split
  · refine qall_bind _ _ _ (mono (own p 2) (stage2 sk m r a p _)) ?_
    intro r2
    split
    · refine qall_bind _ _ _ (mono (own p 1) (stage1 sk m r a p _)) ?_
      intro r1
      split
      · exact qall_bind _ _ _ (mono (own p 0) (stage0 sk m r a p _)) (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

end
end Alias29.U2752.SignerLog.Scan.TargetStages
