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
open Alias29.Images.Tree (htN)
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

theorem seq {α : Type} (f : ℕ → OracleComp HashSpec α) (hf : ∀ i, QAll common (f i)) :
    ∀ n i, QAll common (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem coeff (sd : BitVec 128) (l t g : ℕ) : QAll common (coefsM sd l t g) :=
  qall_bind _ _ _ (seq _ (fun _ => qall_query _ _ _ (prf _ _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

section
variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
include hl ht

theorem chain (lf c : ℕ) (ends : List Node) (hf : lf < htN l) (hc : c < chainsL l) :
    ∀ n st x, st + n < widthL l c → QAll common (chainL l t lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x _; exact qall_pure _ _
  | succ n ih =>
    intro st x h
    exact qall_query _ _ _ (step (cls_step l t lf c st ends x hl ht hf hc (by omega))) fun a =>
      qall_bind _ _ _ (ih (st+1) _ (by omega)) fun _ => qall_pure _ _

theorem chains (lf : ℕ) (co : List ℕ) (hf : lf < htN l) :
    ∀ k c ends, c+k ≤ chainsL l → QAll common (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact qall_pure _ _
  | succ k ih =>
    intro c ends h
    have hw : 0 < widthL l c := by unfold widthL; split_ifs <;> omega
    exact qall_bind _ _ _ (chain l t hl ht lf c ends hf (by omega) (widthL l c - 1) 0 _ (by omega))
      fun _ => qall_bind _ _ _ (ih (c+1) _ (by omega)) fun _ => qall_pure _ _

theorem walk (sk : SecretKey) :
    ∀ k i co, i+k ≤ htN l → QAll common (walkL sk l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact qall_pure _ _
  | succ k ih =>
    intro i co h
    refine qall_bind _ _ _ ?_ fun co' =>
      qall_bind _ _ _ (chains l t hl ht i co' (by omega) (chainsL l) 0 [] (by omega)) fun _ =>
        qall_bind _ _ _ (ih (i+1) co' (by omega)) fun _ => qall_pure _ _
    unfold refreshL
    split
    · exact coeff _ _ _ _
    · exact qall_pure _ _
end

theorem trees (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    ∀ k t, t+k ≤ treesL l → QAll common (treeSeq sk l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact qall_pure _ _
  | succ k ih =>
    intro t h
    exact qall_bind _ _ _ (walk l t hl (by omega) sk (htN l) 0 [] (by omega))
      fun _ => ih (t+1) (by omega)

theorem layer (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    QAll common (treeSeq sk l (treesL l) 0) := trees sk l hl _ _ (by omega)

theorem support (sk : SecretKey) : QAll common (allTrees sk) := by
  unfold allTrees
  exact qall_bind _ _ _ (layer sk 3 (by decide)) fun _ =>
    qall_bind _ _ _ (layer sk 2 (by decide)) fun _ =>
      qall_bind _ _ _ (layer sk 1 (by decide)) fun _ => layer sk 0 (by decide)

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
