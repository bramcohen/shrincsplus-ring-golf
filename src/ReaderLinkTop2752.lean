import ReaderTopCylinder2752
import Uniform2752ReaderPlaceTop
import SignLogStartupLeaves2752
import ReaderLinkStage2752

/-! Exclude key addresses from both parts of the top computation. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000


namespace Exposure
open OracleComp
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Top (packHdr0_fields stepQuery chain chains walk leaves refresh root scanFull triples)
open _root_.Alias29.Images.FieldTree (Node seqM coefsM TAG_CIRCUIT hiMaskOf wireCircuit wirePrf)
open _root_.Uniform2752.KeyTreeSep (QAll qall_pure qall_bind qall_map qall_query)
open _root_.Uniform2752.Reader.PlaceTop (classify_prf)
open _root_.Uniform2752.Reuse.Mask.LogRows (inTop topPacket pass_in)
open _root_.Uniform2752.Reader.Program (queryList)

def noKey (q : Query) :=
  classifyQuery q ≠ .pkMerge ∧ classifyQuery q ≠ .pkRepeat0 ∧ classifyQuery q ≠ .pkRepeat1

def noLower (k : PacketKind) : Prop :=
  ∀ l t i, l < 3 → k ≠ .htLeafFirst l t i ∧ k ≠ .htLeafAgain l t i

def topAllowed (q : Query) := noKey q ∧ noLower (classifyQuery q)

theorem header_safe (w v : ℕ) (tag : w % 256 = 0) (kind : w / 256 % 16 = 0)
    (layer : w / 4096 % 16 = 3) :
    (classifyWords w v ≠ .pkMerge ∧ classifyWords w v ≠ .pkRepeat0 ∧
      classifyWords w v ≠ .pkRepeat1) ∧
      noLower (classifyWords w v) := by
  have nm : w ≠ 0x80003200 := by omega
  have nr : w % 8589934592 ≠ 0x80003a00 := by omega
  simp [noLower,classifyWords,tag,kind,layer,nm,nr]

theorem safe_circuit (w j i st : ℕ) (ns : List Node) :
    topAllowed (wireCircuit 1 (by decide) 0 3 w j i st ns) := by
  obtain ⟨tag,hk,layer,_⟩ := packHdr0_fields TAG_CIRCUIT 0 3 j i st (hiMaskOf ns)
  unfold topAllowed noKey wireCircuit
  rw [classify_mk _ (by simp only [if_true]; intro e; rw [e] at tag; exact absurd tag (by decide))]
  simp only [if_true]
  exact header_safe _ _ tag hk layer

#print axioms header_safe
#print axioms safe_circuit
theorem noKey_step (lf c st : Nat) (ends : List Node) (x : Node) :
    topAllowed (stepQuery lf c st ends x) := by
  unfold stepQuery
  split
  · exact safe_circuit _ _ _ _ _
  · exact safe_circuit _ _ _ _ _

theorem qall_chain_noKey (lf c : Nat) (ends : List Node) :
    ∀ n st x, QAll topAllowed (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (noKey_step lf c st ends x) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_chains_noKey (lf : Nat) (co : List Nat) :
    ∀ k c ends, QAll topAllowed (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends; exact qall_pure _ _
  | succ k ih =>
    intro c ends
    exact qall_bind _ _ _ (qall_chain_noKey lf c ends _ _ _) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_seqM_noKey {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, QAll topAllowed (f i)) : ∀ n i, QAll topAllowed (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem safe_prf (b : Bool) (w j i : ℕ) (k : BitVec 128) :
    topAllowed (wirePrf b 3 w j i k) := by
  unfold topAllowed noKey
  rw [classify_prf]
  simp [noLower]

theorem qall_coefs_noKey (seed : BitVec 128) (tree g : Nat) : QAll topAllowed (coefsM seed 3 tree g) :=
  qall_bind _ _ _ (qall_seqM_noKey _ (fun _ => qall_query _ _ _ (safe_prf _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_walk_noKey (sk : SecretKey) : ∀ k i co, QAll topAllowed (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co; exact qall_pure _ _
  | succ k ih =>
    intro i co
    refine qall_bind _ _ _ ?_ fun _ =>
      qall_bind _ _ _ (qall_chains_noKey _ _ _ _ _) fun _ =>
        qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _
    unfold refresh
    split
    · exact qall_coefs_noKey _ _ _
    · exact qall_pure _ _

theorem qall_leaves_noKey (sk : SecretKey) : QAll topAllowed (leaves sk) := qall_walk_noKey sk _ _ _

#print axioms noKey_step
#print axioms qall_chain_noKey
#print axioms qall_chains_noKey
#print axioms qall_seqM_noKey
#print axioms qall_coefs_noKey
#print axioms qall_walk_noKey
#print axioms qall_leaves_noKey


theorem transport_all {P : Query → Prop} (imp : ∀ q, P q → topAllowed q)
    {α : Type} (p : OracleComp HashSpec α) (ok : QAll P p) : QAll topAllowed p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    exact ⟨imp q ok.1,fun v => ih v (ok.2 v)⟩

theorem top_safe (sk : SecretKey) : QAll topAllowed (root scanFull sk) := by
  have imp : ∀ q, inTop q → topAllowed q := by
    intro q h
    have ht := h.2
    constructor
    · unfold noKey
      exact ⟨fun e => by rw [e] at ht; exact ht,
        fun e => by rw [e] at ht; exact ht, fun e => by rw [e] at ht; exact ht⟩
    · intro l t i hl
      have casesL : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases casesL with rfl | rfl | rfl <;> constructor <;> intro he <;>
        rw [he] at ht <;> exact ht
  unfold root
  exact qall_bind _ _ _ (qall_leaves_noKey sk) fun ls =>
    qall_map _ _ _ (transport_all imp _ (pass_in (triples ls)))

theorem safe_on_list {α : Type} (p : OracleComp HashSpec α) (h : Hash)
    (ok : QAll topAllowed p) (q : Query) (mem : q ∈ queryList h p) : topAllowed q := by
  induction p using OracleComp.inductionOn with
  | pure a => cases mem
  | query_bind r k ih =>
    change q ∈ r :: queryList h (k (h r)) at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1
    · exact ih (h r) (ok.2 _) tail

theorem signer_only (sk : SecretKey) (h : Hash) (q : Query) (key : ¬ noKey q)
    (hit : internalCall sk h q) :
    ∃ m, q ∈ queryList h (CappedWriter.programs .sign (sk,m)) :=
  hit.resolve_right (fun mem => key (safe_on_list _ h (top_safe sk) q mem).1)

#print axioms safe_prf
#print axioms transport_all
#print axioms top_safe
#print axioms safe_on_list
#print axioms signer_only
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
