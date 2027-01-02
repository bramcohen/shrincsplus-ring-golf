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
open _root_.Alias29.U2752.LeafDispatch (Packet)
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire

def leafNext (l t n : ℕ) (a : BitVec 256) : Query :=
  mkQuery 1 le_rfl fun
    | 0 => BitVec.ofNat 64 (256 + l * 4096 + n * 65536 + 2048)
    | 1 => BitVec.ofNat 64 t
    | 2 => a.extractLsb' 0 64
    | 3 => a.extractLsb' 64 64
    | 4 => a.extractLsb' 128 64
    | 5 => a.extractLsb' 192 64
    | _ => 0

def step (q : Query) (a : BitVec 256) : Option Query :=
  match classifyQuery q with
  | .htLeafFirst l t n => some (leafNext l t n a)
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

theorem leaf_steps (p : Packet) (a b : BitVec 256) :
    step (mkQuery 1 le_rfl p.input) a = some (mkQuery 1 le_rfl (p.again a)) ∧
    step (mkQuery 1 le_rfl (p.again a)) b = none ∧
    mkQuery 1 le_rfl p.input ≠ mkQuery 1 le_rfl (p.again a) := by
  refine ⟨?_,?_,?_⟩
  · rw [step, classify_input]
    have tree : BitVec.ofNat 64 p.tree.toNat = p.tree := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.tree.isLt]
    change some (leafNext p.layer.val p.tree.toNat p.leaf.val a) = _
    unfold leafNext
    rw [tree]
    rfl
  · rw [step, classify_again]
  · intro e
    have h := congrArg classifyQuery e
    rw [classify_input, classify_again] at h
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
#print axioms leaf_steps
#print axioms pk_steps
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
