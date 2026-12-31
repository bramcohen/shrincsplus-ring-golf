import Uniform2752ReaderPacketLinks

/-! The linked packet pool is finite even for a site predicate given
as a proposition. The low byte excludes both ring families. -/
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

def Low (q : Query) := q.1 = 0 ∧ q.2.toNat % 256 = 0 ∧ Route.Plain q

private theorem low_of_word (q : Query)
    (e : (unpackWord q.2 0).toNat % 256 = 0) : q.2.toNat % 256 = 0 := by
  simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, pow_zero, Nat.div_one] at e
  exact (Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)).symm.trans e

theorem low_packet (w : ℕ → BitVec 64) (h : (w 0).toNat % 256 = 0) :
    Low (mkQuery 1 le_rfl w) := by
  refine ⟨rfl, low_of_word _ ?_, plain_packet w h⟩
  rw [query_word 1 le_rfl _ (by decide : 0 < 8*1)]
  exact h

theorem low_merge (p : BitVec 128 × BitVec 128) : Low (merge p) := by
  unfold merge
  apply low_packet
  change (0x80003200#64).toNat % 256 = 0
  decide +kernel

theorem low_repeat (a : BitVec 256) : Low (repeatQ 0 a) ∧ Low (repeatQ 1 a) := by
  unfold repeatQ
  constructor <;> apply low_packet
  · change (_root_.Alias29.Images.Pk.header 0).toNat % 256 = 0
    decide +kernel
  · change (_root_.Alias29.Images.Pk.header 1).toNat % 256 = 0
    decide +kernel

def pool (keep : Query → Prop) : Finset Query :=
  (Finset.univ.image (fun a : BitVec 512 => (⟨0,a⟩ : Query))).filter keep

theorem in_pool {keep : Query → Prop} {q : Query} (low : Low q) (h : keep q) :
    q ∈ pool keep := by
  refine Finset.mem_filter.mpr ⟨?_,h⟩
  rcases q with ⟨n,a⟩
  have e : n = 0 := low.1
  subst n
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem of_pool {keep : Query → Prop} {q : Query} (h : q ∈ pool keep) : keep q :=
  (Finset.mem_filter.mp h).2

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks
