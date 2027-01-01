import Uniform2752NonceGenuineMatch

/-! NonceGenuineSwap2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
variable {D : Finset Query} (sk : SecretKey)

open Uniform2754.Calls (Fair)

theorem requestTag (sd : BitVec 128) (a : Address) : (request sd a).2.toNat % 256 = 1 := by
  have t := wirePrf_toNat false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val sd
  have hl := hdr_low (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val
  have w1 := (BitVec.ofNat 64 a.1.2.1.val).isLt
  have sl := sd.isLt
  have tq : (Alias29.U2754.Images.request sd a).2.toNat =
      (packHdr0 1 (if false = true then 1 else 0) a.1.1.val a.1.2.2.val a.2.val 0 0).toNat +
        (BitVec.ofNat 64 a.1.2.1.val).toNat * 2^64 + sd.toNat * 2^128 := t
  omega

theorem matchedOffRequest {q : D} {i : Index} (e : (matching sk D).rel q i)
    (sd : BitVec 128) (a : Address) : request sd a ≠ q.val := by
  intro eq
  have low := requestTag sd a
  rw [eq] at low
  change genuineAt sk q i at e
  cases i with
  | inl l => rw [e.2,seedTag] at low; contradiction
  | inr m =>
    change q.val = saltQuery sk m at e
    rw [e,saltTag] at low
    contradiction

variable (cover : ∀ a, request (installationSeed sk) a ∈ D)

def physical (r : RawTable) (v : Index → BitVec 256) (h : Tables D) :=
  install (installationSeed sk) D cover r ((matching sk D).read v h)

theorem physical_hit (r : RawTable) (v : Index → BitVec 256) (h : Tables D)
    {q : D} {i : Index} (e : (matching sk D).rel q i) :
    physical sk cover r v h q = v i :=
  (untouched _ _ cover r _ q (matchedOffRequest sk e _)).trans ((matching sk D).hit v h e)

theorem physical_miss (r : RawTable) (v : Index → BitVec 256) (h : Tables D)
    {q : D} (e : ¬ ∃ i, (matching sk D).rel q i) :
    physical sk cover r v h q = install (installationSeed sk) D cover r h q := by
  let sd := installationSeed sk
  unfold physical
  by_cases hit : ∃ a, select sd D cover a = q
  · obtain ⟨a,rfl⟩ := hit
    unfold install
    rw [Fair.fill_at,Fair.fill_at]
  · have no : ∀ a, request sd a ≠ q.val := fun a eq => hit ⟨a,Subtype.ext eq⟩
    rw [untouched _ _ _ _ _ q no,untouched _ _ _ _ _ q no]
    exact (matching sk D).miss v h e

theorem physical_commute (r : RawTable) (v : Index → BitVec 256) (h z : Tables D)
    (A : D → Prop) (off : ∀ q : ↥D, Gen sk q.val → ¬ A q) :
    physical sk cover r v (overlay A h z) = overlay A (physical sk cover r v h) z := by
  let sd := installationSeed sk
  unfold physical
  rw [(matching sk D).commute A (fun q i e => off q (matchedGen sk e))]
  funext q
  by_cases hit : ∃ a, select sd D cover a = q
  · obtain ⟨a,rfl⟩ := hit
    have no := off (select sd D cover a) (request_gen sk sd a (installationSeed_ok sk))
    simp only [overlay,if_neg no]
    unfold install
    rw [Fair.fill_at,Fair.fill_at]
  · have no : ∀ a, request sd a ≠ q.val := fun a eq => hit ⟨a,Subtype.ext eq⟩
    unfold overlay
    rw [untouched _ _ cover r _ q no,untouched _ _ cover r _ q no]

#print axioms requestTag
#print axioms matchedOffRequest
#print axioms physical_hit
#print axioms physical_miss
#print axioms physical_commute
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
