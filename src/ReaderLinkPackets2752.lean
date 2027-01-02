import VerifierLeafPacket
import ReaderLinkTargets2752
import Uniform2752PacketClassifier

/-! ReaderLinkPackets2752. -/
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

variable {N : ℕ}

open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire

def leafNext (q : Query) (a : BitVec 256) : Query :=
  mkQuery 1 le_rfl fun w =>
    if w = 0 then ((unpackWord q.2 0 <<< (24 : ℕ)) >>> (24 : ℕ)) + 1024#64 + 1024#64
    else if w = 1 then unpackWord q.2 1
    else if w = 2 then a.extractLsb' 0 64
    else if w = 3 then a.extractLsb' 64 64
    else if w = 4 then a.extractLsb' 128 64
    else if w = 5 then a.extractLsb' 192 64
    else 0

def step (q : Query) (a : BitVec 256) : Option Query :=
  match classifyQuery q with
  | .htLeafFirst _ _ _ => some (leafNext q a)
  | .pkMerge => some (Pk.repeatQ 0 a)
  | .pkRepeat0 => some (Pk.repeatQ 1 a)
  | _ => none

def unpack (r : Query) : BitVec 256 :=
  BitVec.ofNat 256 ((unpackWord r.2 2).toNat + 2^64 * (unpackWord r.2 3).toNat +
    2^128 * (unpackWord r.2 4).toNat + 2^192 * (unpackWord r.2 5).toNat)

theorem unpack_payload (w : ℕ → BitVec 64) (a : BitVec 256)
    (h2 : w 2 = a.extractLsb' 0 64) (h3 : w 3 = a.extractLsb' 64 64)
    (h4 : w 4 = a.extractLsb' 128 64) (h5 : w 5 = a.extractLsb' 192 64) :
    unpack (mkQuery 1 le_rfl w) = a := by
  unfold unpack
  rw [query_word 1 le_rfl w (show 2 < 8 * 1 by decide),
      query_word 1 le_rfl w (show 3 < 8 * 1 by decide),
      query_word 1 le_rfl w (show 4 < 8 * 1 by decide),
      query_word 1 le_rfl w (show 5 < 8 * 1 by decide), h2, h3, h4, h5]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one]
  have ha := a.isLt
  omega

theorem step_payload (q : Query) (a : BitVec 256) (r : Query)
    (h : step q a = some r) : unpack r = a := by
  unfold step at h
  split at h
  · cases h
    unfold leafNext
    apply unpack_payload <;> rfl
  · cases h
    unfold Pk.repeatQ
    apply unpack_payload <;> rfl
  · cases h
    unfold Pk.repeatQ
    apply unpack_payload <;> rfl
  · contradiction

def packetRule (prescribed : Query → Option Answer) : PacketRule where
  prescribed := prescribed
  next q a := step q (BitVec.ofFin a)
  recover _ r := (unpack r).toFin
  decode q a r h := congrArg BitVec.toFin (step_payload q (BitVec.ofFin a) r h).symm

def nonceOf (q : Query) := (unpackWord q.2 0).toNat / 2^33 % 128

open _root_.Alias29.Images.FieldTree (hiMaskOf)

theorem leaf_input (p : Packet) :
    classifyQuery p.query = .htLeafFirst p.layer.val p.tree.toNat (p.leaf % 4096) ∧
    nonceOf p.query = p.nonce.val := by
  have hl := p.layer.isLt
  have hf : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hn := p.nonce_lt
  have hm := p.mask_lt
  have e : (p.input 0).toNat = 1 * 2^8 + p.layer.val * 2^12 + (p.leaf % 4096) * 2^16 +
      0 * 2^28 + p.nonce.val * 2^33 + hiMaskOf p.nodes * 2^40 := by
    rw [p.input_head, BitVec.toNat_ofNat, Packet.head]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [p.query_eq]
  constructor
  · rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl hf (by decide)
      (by omega) hm (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))]
    change PacketKind.htLeafFirst _ (BitVec.ofNat 64 p.tree.toNat).toNat _ = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.tree.isLt]
  · rw [nonceOf, query_word 1 le_rfl p.input (show 0 < 8 * 1 by decide), e]
    omega

theorem leaf_repeat (p : Packet) (a : BitVec 256) :
    classifyQuery (p.repeatQuery a) = .htLeafAgain p.layer.val p.tree.toNat (p.leaf % 4096) ∧
    nonceOf (p.repeatQuery a) = p.nonce.val := by
  have hl := p.layer.isLt
  have hf : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hn := p.nonce_lt
  have e : (p.again a 0).toNat = 9 * 2^8 + p.layer.val * 2^12 + (p.leaf % 4096) * 2^16 +
      0 * 2^28 + p.nonce.val * 2^33 + 0 * 2^40 := by
    rw [p.again_head, BitVec.toNat_ofNat, Packet.head]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [p.repeatQuery_eq]
  constructor
  · rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl hf (by decide)
      (by omega) (by decide) (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))]
    change PacketKind.htLeafAgain _ (BitVec.ofNat 64 p.tree.toNat).toNat _ = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.tree.isLt]
  · rw [nonceOf, query_word 1 le_rfl (p.again a) (show 0 < 8 * 1 by decide), e]
    omega

theorem leaf_steps (p : Packet) (a b : BitVec 256) :
    step p.query a = some (p.repeatQuery a) ∧
    step (p.repeatQuery a) b = none ∧ p.query ≠ p.repeatQuery a := by
  refine ⟨?_,?_,?_⟩
  · rw [step, (leaf_input p).1]
    change some (leafNext p.query a) = _
    rw [leafNext, p.query_eq, p.repeatQuery_eq,
        query_word 1 le_rfl p.input (show 0 < 8 * 1 by decide),
        query_word 1 le_rfl p.input (show 1 < 8 * 1 by decide), p.header a]
    rfl
  · rw [step, (leaf_repeat p a).1]
  · intro e
    have h := congrArg classifyQuery e
    rw [(leaf_input p).1, (leaf_repeat p a).1] at h
    contradiction

theorem pk_steps (p : Startup.Node × Startup.Node) (a b c : BitVec 256) :
    step (Pk.merge p) a = some (Pk.repeatQ 0 a) ∧
    step (Pk.repeatQ 0 a) b = some (Pk.repeatQ 1 b) ∧
    step (Pk.repeatQ 1 b) c = none ∧
    Pk.merge p ≠ Pk.repeatQ 0 a ∧ Pk.repeatQ 0 a ≠ Pk.repeatQ 1 b ∧
    Pk.merge p ≠ Pk.repeatQ 1 b := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [step, classify_merge]
  · rw [step, (classify_repeat a).1]
  · rw [step, (classify_repeat b).2]
  all_goals
    intro e
    have h := congrArg classifyQuery e
    simp only [classify_merge,(classify_repeat a).1,(classify_repeat b).2] at h
    contradiction

#print axioms unpack_payload
#print axioms step_payload
#print axioms packetRule
#print axioms leaf_input
#print axioms leaf_repeat
#print axioms leaf_steps
#print axioms pk_steps
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
