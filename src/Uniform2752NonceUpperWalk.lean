import Uniform2754ImagesAddress
import Uniform2752ReaderPlaceLayers
import Uniform2752NonceCellRow

/-! Common support of the four-layer schedule. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM.UpperWalk
open ShrincsGolf OracleComp
open Uniform2752.Reader.PlaceLayers
open Uniform2752.KeyTreeSep (QAll qall_query qall_bind qall_pure)
open Alias29.U2752.MaskClasses (inG G2752)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.Images.FieldTree (Node seqM coefsM wirePrf)
open Alias29.Images.Tree (htN seed128)
open Alias29.Images.FieldTree (grpCalls nGrps wirePrfHt)
open Alias29.U2754.Images (Address request)
open Uniform2752.Reader.PlaceTop (classify_prf)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def common (q : Query) := q ∈ G2752

theorem step {q : Query} {k : ℕ} (h : cls q = some k) : common q := by
  change inG (classifyQuery q)
  unfold cls at h
  cases e : classifyQuery q <;> rw [e] at h <;> first | trivial | contradiction

theorem prf (b : Bool) (l t i j : ℕ) (sd : BitVec 128) : common (wirePrf b l t i j sd) := by
  change inG (classifyQuery _)
  rw [classify_prf]
  trivial

def Allowed (sk : SecretKey) (q : Query) :=
  (∃ k, cls q = some k) ∨ ∃ a : Address, q = request (seed128 sk) a

theorem Allowed.commonCell {sk : SecretKey} {q : Query} (ok : Allowed sk q) : common q := by
  rcases ok with ⟨k,h⟩ | ⟨a,rfl⟩
  · exact step h
  · exact prf false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val (seed128 sk)

theorem treeBound (l : Fin 4) : treesL l.val = Alias29.U2754.Images.trees l := by
  fin_cases l <;> rfl

theorem coeffQuery (sk : SecretKey) (l t g j : ℕ) (hl : l < 4) (ht : t < treesL l)
    (hg : g < nGrps l) (hj : j < grpCalls l g) :
    Allowed sk (wirePrfHt l t g j (seed128 sk)) := by
  have bound : t < Alias29.U2754.Images.trees ⟨l,hl⟩ := by rw [← treeBound]; exact ht
  let a : Address := ⟨⟨⟨l,hl⟩,⟨t,bound⟩,⟨g,hg⟩⟩,⟨j,hj⟩⟩
  exact .inr ⟨a,rfl⟩

theorem seq {α : Type} (sk : SecretKey) (m : ℕ) (f : ℕ → OracleComp HashSpec α)
    (hf : ∀ i < m, QAll (Allowed sk) (f i)) :
    ∀ n i, i+n ≤ m → QAll (Allowed sk) (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i _; exact qall_pure _ _
  | succ n ih =>
    intro i le
    exact qall_bind _ _ _ (hf i (by omega)) fun _ =>
      qall_bind _ _ _ (ih (i+1) (by omega)) fun _ => qall_pure _ _

theorem coeff (sk : SecretKey) (l t g : ℕ) (hl : l < 4) (ht : t < treesL l)
    (hg : g < nGrps l) : QAll (Allowed sk) (coefsM (seed128 sk) l t g) := by
  unfold coefsM
  exact qall_bind _ _ _ (seq sk (grpCalls l g) _ (fun i hi =>
    qall_query _ _ _ (coeffQuery sk l t g i hl ht hg hi) fun _ => qall_pure _ _)
    (grpCalls l g) 0 (by omega)) fun _ => qall_pure _ _

section
variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
include hl ht

theorem chain (sk : SecretKey) (lf c : ℕ) (ends : List Node) (hf : lf < htN l) (hc : c < chainsL l) :
    ∀ n st x, st + n < widthL l c → QAll (Allowed sk) (chainL l t lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x _; exact qall_pure _ _
  | succ n ih =>
    intro st x h
    exact qall_query _ _ _ (Or.inl ⟨_,cls_step l t lf c st ends x hl ht hf hc (by omega)⟩ : Allowed sk (stepL l t lf c st ends x)) fun a =>
      qall_bind _ _ _ (ih (st+1) _ (by omega)) fun _ => qall_pure _ _

theorem chains (sk : SecretKey) (lf : ℕ) (co : List ℕ) (hf : lf < htN l) :
    ∀ k c ends, c+k ≤ chainsL l → QAll (Allowed sk) (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact qall_pure _ _
  | succ k ih =>
    intro c ends h
    have hw : 0 < widthL l c := by unfold widthL; split_ifs <;> omega
    exact qall_bind _ _ _ (chain l t hl ht sk lf c ends hf (by omega) (widthL l c - 1) 0 _ (by omega))
      fun _ => qall_bind _ _ _ (ih (c+1) _ (by omega)) fun _ => qall_pure _ _

theorem walk (sk : SecretKey) :
    ∀ k i co, i+k ≤ htN l → QAll (Allowed sk) (walkL sk l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact qall_pure _ _
  | succ k ih =>
    intro i co h
    refine qall_bind _ _ _ ?_ fun co' =>
      qall_bind _ _ _ (chains l t hl ht sk i co' (by omega) (chainsL l) 0 [] (by omega)) fun _ =>
        qall_bind _ _ _ (ih (i+1) co' (by omega)) fun _ => qall_pure _ _
    unfold refreshL
    split
    · exact coeff sk l t (i/12) hl ht (by unfold nGrps; omega)
    · exact qall_pure _ _
end

theorem trees (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    ∀ k t, t+k ≤ treesL l → QAll (Allowed sk) (treeSeq sk l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact qall_pure _ _
  | succ k ih =>
    intro t h
    exact qall_bind _ _ _ (walk l t hl (by omega) sk (htN l) 0 [] (by omega))
      fun _ => ih (t+1) (by omega)

theorem layer (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    QAll (Allowed sk) (treeSeq sk l (treesL l) 0) := trees sk l hl _ _ (by omega)

theorem allowed (sk : SecretKey) : QAll (Allowed sk) (allTrees sk) := by
  unfold allTrees
  exact qall_bind _ _ _ (layer sk 3 (by decide)) fun _ =>
    qall_bind _ _ _ (layer sk 2 (by decide)) fun _ =>
      qall_bind _ _ _ (layer sk 1 (by decide)) fun _ => layer sk 0 (by decide)

theorem support (sk : SecretKey) : QAll common (allTrees sk) :=
  Alias29.U2752.SignerLog.Scan.TargetStages.mono (P := Allowed sk)
    (fun _ h => h.commonCell) (allowed sk)

#print axioms Allowed.commonCell
#print axioms treeBound
#print axioms coeffQuery
#print axioms allowed
#print axioms step
#print axioms prf
#print axioms seq
#print axioms coeff
#print axioms chain
#print axioms chains
#print axioms walk
#print axioms trees
#print axioms layer
#print axioms support
end Uniform2752.Reader.PM.UpperWalk
