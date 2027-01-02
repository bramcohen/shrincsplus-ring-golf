import R9aPaymentPlace2752
import SignTopTokens
import Uniform2752NonceMaskOpening
import Uniform2752FinalPOuterDecoderP
import Uniform2752ReaderPanels

/-! The pointwise installed decoder identity of ReaderDecoderProjection2752.md. -/
namespace Uniform2752.Reader.DecoderProjection
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2754
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Census (Mask)
open _root_.Short2755.Primary.RootGame.Alias29.External
open _root_.Short2755.Primary.RootGame.Alias29.External.Projection (screened numberOf)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open _root_.Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory (acceptedAt)
open _root_.Uniform2752.Digest (good layout pick)
open _root_.Uniform2752.Digest.Payment (held)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3700000

def pairCarry (pair : Node × Node) : DigestP.Carry point2752 :=
  fun p _ _ _ _ => ⟨_root_.Alias29.U2752.Top.markFor pair p.2.2.2.val, _root_.Alias29.U2752.Top.token_lt _⟩

private theorem order_token (u : DigestP.X × DigestP.X ×
    _root_.Alias29.U2754.MapP.Output point2752.h × DigestP.Aux point2752) :
    (DigestP.order point2752 u).2.2.2.2.1 = u.2.2.2.2.2.1 := by
  rcases u with ⟨x,y,⟨⟨a,b⟩,label⟩,aux⟩
  rfl

theorem layout_token (a : BitVec 256) (h : good a) :
    (DigestP.layout point2752 ⟨a.toFin,h⟩).2.2.2.2.1 = (layout ⟨a,h⟩).2 := by
  apply Fin.ext
  change ((DigestP.order point2752
    (DigestP.mapped point2752 (DigestP.permute point2752
      (DigestP.fields point2752 (DigestP.accepted point2752 ⟨a.toFin,h⟩))))).2.2.2.2.1).val =
    (layout ⟨a,h⟩).2.val
  rw [order_token]
  rfl

theorem check_pick (m : Mask (Fin 512)) (pair : Node × Node) (a : BitVec 256) :
    Draw2754P.check point2752 m (pairCarry pair) a.toFin = true ↔
      ∃ p, pick (mark pair) a = some p ∧ p ∈ m.allowed := by
  by_cases h : good a
  · have hp : DigestP.good point2752 (DigestP.limbs a.toFin) := h
    have place : (DigestP.layout point2752 ⟨a.toFin,hp⟩).1 = (layout ⟨a,h⟩).1.1 :=
      _root_.Uniform2752.Digest.Payment.layout_eq a h
    have token := layout_token a h
    simp only [Draw2754P.check, dif_pos hp, pick, dif_pos h, decide_eq_true_eq,
      pairCarry, place, token, mark]
    by_cases hit : (layout ⟨a,h⟩).2 = mark pair (layout ⟨a,h⟩).1
    · simp only [mark] at hit
      rw [if_pos hit]
      constructor
      · intro both
        exact ⟨_, rfl, both.1⟩
      · rintro ⟨p, eq, mem⟩
        have same := Option.some.inj eq
        subst p
        exact ⟨mem, hit⟩
    · simp only [mark] at hit
      simp [hit]
  · have hp : ¬DigestP.good point2752 (DigestP.limbs a.toFin) := h
    simp [Draw2754P.check, pick, hp, h]

private theorem wide_test {f : Failures} (z : usable f) (pair : Node × Node)
    (a : BitVec 256) :
    Wide.Scan2754P.good point2752 (Wide.data z) (pairCarry pair) a.toFin = true ↔
      ∃ p, pick (mark pair) a = some p ∧ acceptedAt f p := by
  rw [Wide.Scan2754P.good, Bool.and_eq_true, check_pick, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, hit, _⟩, live⟩
    rw [_root_.Uniform2752.Digest.Payment.read_pick
      (P := point2752) rfl rfl hit] at live
    exact ⟨p, hit, live⟩
  · rintro ⟨p, hit, live⟩
    refine ⟨⟨p, hit, Search.anyPlace p⟩, ?_⟩
    rw [_root_.Uniform2752.Digest.Payment.read_pick
      (P := point2752) rfl rfl hit]
    exact live

private theorem screen_pick (pair : Node × Node) (a : BitVec 256)
    (test : DigestP.Answer → Bool) (keep : DigestP.Place → Prop)
    (spec : test a.toFin = true ↔ ∃ p, pick (mark pair) a = some p ∧ keep p) :
    screened test a.toFin =
      (pick (mark pair) a).bind (fun p => if held keep p then some a.toFin else none) := by
  cases hit : pick (mark pair) a with
  | none =>
      have off : ¬test a.toFin = true := by
        rintro on
        obtain ⟨_, eq, _⟩ := spec.mp on
        simp [hit] at eq
      simp [screened, off]
  | some p =>
      have same : test a.toFin = true ↔ keep p := by
        constructor
        · intro on
          obtain ⟨q, eq, live⟩ := spec.mp on
          rw [hit] at eq
          exact (Option.some.inj eq).symm ▸ live
        · intro live
          exact spec.mpr ⟨p, hit, live⟩
      simp [screened, held, same]

theorem decoder_pick (f : Failures) (z : usable f) (pair : Node × Node) (a : BitVec 256) :
    decoderP point2752 (quietScan (pairCarry pair)) f a =
      (pick (mark pair) a).bind
        (fun p => if held (acceptedAt f) p then some a.toFin else none) := by
  by_cases h : strong f
  · rw [decoderP, dif_pos h]
    change screened (Draw2754P.check point2752
      (Strong2754P.postedMasked point2752 (quietScan (pairCarry pair)) f h).m
      (pairCarry pair)) a.toFin = _
    exact screen_pick pair a _ (acceptedAt f) (check_pick _ pair a)
  · rw [decoderP, dif_neg h, dif_pos z]
    change screened (Wide.Scan2754P.good point2752 (Wide.data z) (pairCarry pair)) a.toFin = _
    exact screen_pick pair a _ (acceptedAt f) (wide_test z pair a)

#print axioms layout_token
#print axioms check_pick
#print axioms decoder_pick
end
end Uniform2752.Reader.DecoderProjection
