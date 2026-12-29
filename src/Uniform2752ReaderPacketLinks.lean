import Uniform2752ReaderRoute
import Uniform2752PacketClassifier

/-! Exact key packet membership and full-response links. The two leaf
relations are parameters here so the nonce-aware packets can supply
them independently of the key address check. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open _root_.Alias29.Images.Pk (merge repeatQ)
open Alias29.U2752.PacketClassifier
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

def stageBy (kind : PacketKind) (free start finish : Query → Prop) (q : Query) : Stage :=
  if free q then
    match kind with
    | .pkMerge => if ∃ p, merge p = q then .keyStart else .other
    | .pkRepeat0 => if ∃ a, repeatQ 0 a = q then .keyMiddle else .other
    | .pkRepeat1 => if ∃ a, repeatQ 1 a = q then .keyEnd else .other
    | .htLeafFirst .. => if start q then .tipStart else .other
    | .htLeafAgain .. => if finish q then .tipEnd else .other
    | _ => .other
  else .other

def tipWord (q : Query) (a : BitVec 256) (i : ℕ) : BitVec 64 :=
  if i = 0 then ((unpackWord q.2 0 <<< (24 : ℕ)) >>> (24 : ℕ)) + 1024#64 + 1024#64
  else if i = 1 then unpackWord q.2 1
  else if i = 2 then a.extractLsb' 0 64
  else if i = 3 then a.extractLsb' 64 64
  else if i = 4 then a.extractLsb' 128 64
  else if i = 5 then a.extractLsb' 192 64
  else 0

def linkBy (kind : PacketKind) (q : Query) (a : BitVec 256) : Query :=
  match kind with
  | .pkMerge => repeatQ 0 a
  | .pkRepeat0 => repeatQ 1 a
  | _ => mkQuery 1 le_rfl (tipWord q a)

variable (free start finish : Query → Prop)

def stage (free start finish : Query → Prop) (q : Query) :=
  stageBy (classifyQuery q) free start finish q

def link (q : Query) := linkBy (classifyQuery q) q

private theorem start_at {q : Query} (kind : PacketKind) (e : kind = .pkMerge)
    (h : free q) (m : ∃ p, merge p = q) (a : BitVec 256) :
    stageBy kind free start finish q = .keyStart ∧ linkBy kind q a = repeatQ 0 a := by
  subst kind
  simp [stageBy, h, m, linkBy]

private theorem middle_at {q : Query} (kind : PacketKind) (e : kind = .pkRepeat0)
    (h : free q) (m : ∃ a, repeatQ 0 a = q) (b : BitVec 256) :
    stageBy kind free start finish q = .keyMiddle ∧ linkBy kind q b = repeatQ 1 b := by
  subst kind
  simp [stageBy, h, m, linkBy]

private theorem end_at {q : Query} (kind : PacketKind) (e : kind = .pkRepeat1)
    (h : free q) (m : ∃ a, repeatQ 1 a = q) :
    stageBy kind free start finish q = .keyEnd := by
  subst kind
  simp [stageBy, h, m]

private theorem in_image {A B : Type} (f : A → B) (p : A) : ∃ u, f u = f p := ⟨p,rfl⟩

theorem key_start (p : BitVec 128 × BitVec 128) (h : free (merge p)) (a : BitVec 256) :
    stage free start finish (merge p) = .keyStart ∧ link (merge p) a = repeatQ 0 a :=
  start_at free start finish _ (classify_merge p) h (in_image merge p) a

theorem key_middle (a b : BitVec 256) (h : free (repeatQ 0 a)) :
    stage free start finish (repeatQ 0 a) = .keyMiddle ∧
      link (repeatQ 0 a) b = repeatQ 1 b :=
  middle_at free start finish _ (classify_repeat a).1 h (in_image (repeatQ 0) a) b

theorem key_end (b : BitVec 256) (h : free (repeatQ 1 b)) :
    stage free start finish (repeatQ 1 b) = .keyEnd :=
  end_at free start finish _ (classify_repeat b).2 h (in_image (repeatQ 1) b)

theorem plain_of_tag {q : Query} (fr : frame q = none)
    (tag : (unpackWord q.2 0).toNat % 256 = 0) : Route.Plain q := by
  simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, pow_zero, Nat.div_one] at tag
  have low : q.2.toNat % 256 = 0 := (Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)).symm.trans tag
  refine ⟨fr, ?_, ?_⟩
  · intro h
    rw [h] at low
    exact (by decide +kernel : padding.2.toNat % 256 ≠ 0) low
  · rintro (⟨_,s,_⟩ | ⟨_,c,_⟩ | b)
    · rw [s] at tag
      exact (by decide +kernel : (2:ℕ) % 256 ≠ 0) tag
    · omega
    · have := bottom_low q b
      omega

theorem plain_packet (w : ℕ → BitVec 64) (h : (w 0).toNat % 256 = 0) :
    Route.Plain (mkQuery 1 le_rfl w) := by
  refine plain_of_tag (frame_none w (by omega)) ?_
  rw [query_word 1 le_rfl _ (by decide : 0 < 8*1)]
  exact h

theorem plain_merge (p : BitVec 128 × BitVec 128) : Route.Plain (merge p) := by
  unfold merge
  apply plain_packet
  change (0x80003200#64).toNat % 256 = 0
  decide +kernel

theorem plain_repeat (a : BitVec 256) :
    Route.Plain (repeatQ 0 a) ∧ Route.Plain (repeatQ 1 a) := by
  unfold repeatQ
  constructor <;> apply plain_packet
  · change (_root_.Alias29.Images.Pk.header 0).toNat % 256 = 0
    decide +kernel
  · change (_root_.Alias29.Images.Pk.header 1).toNat % 256 = 0
    decide +kernel

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks

/-! Every forward packet carries all four limbs of the preceding
answer. This applies to both repeats at the key and to double tips. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open _root_.Alias29.Images.Pk (repeatQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def Carries (q : Query) (a : BitVec 256) : Prop :=
  ∀ j < 4, unpackWord q.2 (j+2) = a.extractLsb' (64*j) 64

theorem repeat_carries (j : ℕ) (a : BitVec 256) : Carries (repeatQ j a) a := by
  intro i hi
  unfold repeatQ
  rw [query_word 1 _ _ (by omega : i+2 < 8*1)]
  interval_cases i <;> rfl

theorem tip_carries (q : Query) (a : BitVec 256) :
    Carries (mkQuery 1 le_rfl (tipWord q a)) a := by
  intro i hi
  rw [query_word 1 _ _ (by omega : i+2 < 8*1)]
  interval_cases i <;> rfl

private theorem by_kind (kind : _root_.Alias29.U2752.PacketClassifier.PacketKind)
    (q : Query) (a : BitVec 256) : Carries (linkBy kind q a) a := by
  unfold linkBy
  split
  · exact repeat_carries 0 a
  · exact repeat_carries 1 a
  · exact tip_carries q a

theorem link_carries (q : Query) (a : BitVec 256) : Carries (link q a) a :=
  by_kind (_root_.Alias29.U2752.PacketClassifier.classifyQuery q) q a

theorem Carries.unique {q : Query} {a b : BitVec 256} (ha : Carries q a)
    (hb : Carries q b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have limbs := (ha (i/64) (by omega)).symm.trans (hb (i/64) (by omega))
  have bit := congrArg (fun x : BitVec 64 => x.getLsbD (i%64)) limbs
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 64), decide_true,
    Bool.true_and, Nat.div_add_mod] at bit
  exact bit

theorem link_injective (q : Query) : Function.Injective (link q) := by
  intro a b h
  have hb := link_carries q b
  rw [← h] at hb
  exact (link_carries q a).unique hb

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks

/-! From the actual public key comparison and the judge cutoff,
carry and rank to the corresponding word tests. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open _root_.Alias29.Images.Pk (pkRootOf pkSumOf PK_MOD)
open _root_.Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

theorem root_mark (p : BitVec 128 × BitVec 128) (a : BitVec 256) (pk : BitVec 128)
    (e : pkRootOf p a = pk) : keyMark pk.toNat a.toFin := by
  subst pk
  have hd : pkSumOf p.1 p.2 < 5 := Nat.mod_lt _ (by decide)
  have hr : a.toNat % PK_MOD < 2^128 / 5 := Nat.mod_lt _ (by decide +kernel)
  have fit : pkSumOf p.1 p.2 + 5 * (a.toNat % PK_MOD) < 2^128 := by omega
  unfold keyMark pkRootOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  change a.toNat % PK_MOD = _
  omega

theorem draw_mark (a : BitVec 256) (ct nx rank carry : ℕ)
    (cut : hWotsX a < K_HIT_144 * ct * nx)
    (r : hWotsX a % nx = rank) (c : hWotsX a / nx % ct = carry) :
    judgeMark rank carry ct nx a.toFin := by
  have pn : 0 < nx := Nat.pos_of_ne_zero (fun e => by simp [e] at cut)
  have pc : 0 < ct := Nat.pos_of_ne_zero (fun e => by simp [e] at cut)
  have lt : hWotsX a / nx / ct < 128070 :=
    (Nat.div_lt_iff_lt_mul pc).mpr ((Nat.div_lt_iff_lt_mul pn).mpr cut)
  refine ⟨⟨_,lt⟩, ?_⟩
  have e : a.toFin.val % 2^144 = hWotsX a := by
    simp [hWotsX, BitVec.extractLsb'_toNat]
  rw [e, ← r, ← c]
  change hWotsX a = hWotsX a % nx + (hWotsX a / nx % ct + hWotsX a / nx / ct * ct) * nx
  rw [Nat.mod_add_div' (hWotsX a / nx) ct, Nat.mod_add_div']

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks
