import Uniform2752ReaderHits
import VerifierLeafPacket

/-! Link the double stages to the actual nonce-bearing verifier packets.
The supplied site predicate restricts trees and prepared endpoints. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images.FieldTree (hiMaskOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

def Allowed (site : Packet → Prop) (p : Packet) :=
  site p ∧ ((p.layer = 1 ∧ p.leaf < 992) ∨ (p.layer = 2 ∧ p.leaf < 512))

def starts (site : Packet → Prop) (q : Query) :=
  ∃ p, Allowed site p ∧ p.query = q

def finishes (site : Packet → Prop) (q : Query) :=
  ∃ p a, Allowed site p ∧ p.repeatQuery a = q

variable (free : Query → Prop) (site : Packet → Prop)

def physical {sz : Sizes} (tip : List (Entry sz) → Query → Option ℕ)
    (pk : ℕ) (other : List (Entry sz) → Query → Action) : Route sz where
  stage := stage free (starts site) (finishes site)
  link := link
  tip := tip
  pk := pk
  ordinary := other

theorem input_class (p : Packet) (ok : Allowed site p) :
    classifyQuery p.query = .htLeafFirst p.layer.val (p.tree.toNat % 2^64) p.leaf := by
  have hl : p.leaf < 4096 := by rcases ok.2 with h | h <;> omega
  exact classify_circuit 1 p.layer.val p.tree.toNat p.leaf 0 p.nonce.val p.nodes
    p.mask_lt p.layer.isLt hl (by decide) (p.nonce_lt.trans (by decide))
    (Or.inr (Or.inl rfl)) (fun e => absurd e (by decide))

theorem repeat_class (p : Packet) (ok : Allowed site p) (a : BitVec 256) :
    classifyQuery (p.repeatQuery a) =
      .htLeafAgain p.layer.val (p.tree.toNat % 2^64) p.leaf := by
  have hl : p.leaf < 4096 := by rcases ok.2 with h | h <;> omega
  have hn := p.nonce_lt
  have h : (p.again a 0).toNat = 9 * 2^8 + p.layer.val * 2^12 +
      p.leaf * 2^16 + 0 * 2^28 + p.nonce.val * 2^33 + 0 * 2^40 := by
    rw [p.again_head, BitVec.toNat_ofNat, Packet.head, Nat.mod_eq_of_lt hl]
    omega
  rw [p.repeatQuery_eq, classify_mk _ (by rw [h]; omega),
    words_tag0 h (by decide) p.layer.isLt hl (by decide) (by omega)
      (by decide) (Or.inr (Or.inr (Or.inl rfl))) (fun e => absurd e (by decide))]
  rfl

theorem double_plain (p : Packet) (a : BitVec 256) :
    Route.Plain p.query ∧ Route.Plain (p.repeatQuery a) := by
  rw [p.query_eq, p.repeatQuery_eq]
  constructor
  · apply plain_packet
    rw [p.input_head, BitVec.toNat_ofNat, Packet.head, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
    omega
  · apply plain_packet
    rw [p.again_head, BitVec.toNat_ofNat, Packet.head, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
    omega

private theorem tip_at {q : Query} {l w i : ℕ} (k : PacketKind)
    (e : k = .htLeafFirst l w i) (h : free q) (first : starts site q) :
    stageBy k free (starts site) (finishes site) q = .tipStart := by
  subst k
  simp [stageBy, h, first]

private theorem end_at_tip {q : Query} {l w i : ℕ} (k : PacketKind)
    (e : k = .htLeafAgain l w i) (h : free q) (last : finishes site q) :
    stageBy k free (starts site) (finishes site) q = .tipEnd := by
  subst k
  simp [stageBy, h, last]

theorem double_start (p : Packet) (ok : Allowed site p) (h : free p.query) :
    stage free (starts site) (finishes site) p.query = .tipStart :=
  tip_at free site _ (input_class site p ok) h ⟨p,ok,rfl⟩

theorem double_end (p : Packet) (ok : Allowed site p) (a : BitVec 256)
    (h : free (p.repeatQuery a)) :
    stage free (starts site) (finishes site) (p.repeatQuery a) = .tipEnd :=
  end_at_tip free site _ (repeat_class site p ok a) h ⟨p,a,ok,rfl⟩

private theorem tip_link {l w i : ℕ} (k : PacketKind) (e : k = .htLeafFirst l w i)
    (q : Query) (a : BitVec 256) : linkBy k q a = mkQuery 1 le_rfl (tipWord q a) := by
  subst k
  rfl

private theorem tip_one (v : ℕ → BitVec 64) (a : BitVec 256) :
    tipWord (mkQuery 1 le_rfl v) a 1 = v 1 := by
  rw [tipWord, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]
  exact query_word 1 le_rfl v (by decide : 1 < 8*1)

private theorem tip_zero (v : ℕ → BitVec 64) (a : BitVec 256) :
    tipWord (mkQuery 1 le_rfl v) a 0 =
      ((v 0 <<< (24 : ℕ)) >>> (24 : ℕ)) + 1024#64 + 1024#64 := by
  rw [tipWord, if_pos rfl, query_word 1 le_rfl v (by decide : 0 < 8*1)]

private theorem word_ext (v u : ℕ → BitVec 64) (zero : v 0 = u 0) (one : v 1 = u 1)
    (rest : ∀ i, i ≠ 0 → i ≠ 1 → v i = u i) : v = u := by
  funext i
  by_cases h : i = 0
  · exact h.symm ▸ zero
  by_cases k : i = 1
  · exact k.symm ▸ one
  exact rest i h k

private theorem tip_payload (q : Query) (p : Packet) (a : BitVec 256)
    (i : ℕ) (h : i ≠ 0) (k : i ≠ 1) : tipWord q a i = p.again a i := by
  rw [tipWord, if_neg h, if_neg k, Packet.again, if_neg h, if_neg k]

private theorem first_tree (p : Packet) :
    p.input 1 = BitVec.ofNat 64 p.tree.toNat := by
  rw [Packet.input, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]

private theorem next_tree (p : Packet) (a : BitVec 256) :
    p.again a 1 = BitVec.ofNat 64 p.tree.toNat := by
  rw [Packet.again, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]

private theorem tip_words (p : Packet) (a : BitVec 256) :
    tipWord (mkQuery 1 le_rfl p.input) a = p.again a :=
  word_ext (tipWord (mkQuery 1 le_rfl p.input) a) (p.again a)
    ((tip_zero p.input a).trans (p.header a))
    ((tip_one p.input a).trans ((first_tree p).trans (next_tree p a).symm))
    (tip_payload (mkQuery 1 le_rfl p.input) p a)

theorem double_link (p : Packet) (ok : Allowed site p) (a : BitVec 256) :
    link p.query a = p.repeatQuery a := by
  refine (tip_link _ (input_class site p ok) p.query a).trans ?_
  rw [p.repeatQuery_eq, p.query_eq, tip_words]

theorem double_hit {sz : Sizes}
    (tip : List (Entry sz) → Query → Option ℕ) (pk : ℕ)
    (other : List (Entry sz) → Query → Action)
    (p : Packet) (ok : Allowed site p) (a b : BitVec 256)
    (es tail : List (Entry sz)) (one : Recorded es p.query a tail)
    (first : free p.query) (last : free (p.repeatQuery a))
    (hit : tip es (p.repeatQuery a) = some (projection 119 131 b.toFin)) :
    ((physical free site tip pk other).quote es (p.repeatQuery a)).bid.target b.toFin :=
  (physical free site tip pk other).tip_hit (b := b) one (double_plain p a).1
    (double_start free site p ok first) (double_end free site p ok a last)
    (double_link site p ok a) hit

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks
