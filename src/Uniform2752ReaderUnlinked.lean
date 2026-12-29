import Uniform2752ReaderDispatch

/-! Only zero-tag packets can be linked. Ring and chain input
witnesses therefore reach the ordinary price branch. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open _root_.Alias29.U2752.PacketClassifier
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

def unlinked : PacketKind → Prop
  | .pkMerge | .pkRepeat0 | .pkRepeat1 | .htLeafFirst .. | .htLeafAgain .. => False
  | _ => True

private theorem tag_words (x y : ℕ) (h : x % 256 ≠ 0) :
    unlinked (classifyWords x y) := by
  unfold classifyWords
  dsimp only
  rw [if_neg h]
  split_ifs <;> trivial

theorem nonzero_tag (q : Query) (h : q.2.toNat % 256 ≠ 0) : unlinked (classifyQuery q) := by
  have ht : (unpackWord q.2 0).toNat % 256 ≠ 0 := by
    simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.mul_zero, pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
    exact h
  unfold classifyQuery
  split
  · trivial
  split
  · trivial
  exact tag_words _ _ ht

theorem chain_kind {q : Query} {layer tree leaf digit step : ℕ}
    (h : classifyQuery q = .wotsChain layer tree leaf digit step) :
    unlinked (classifyQuery q) := by
  rw [h]
  trivial

private theorem no_link (k : PacketKind) (free start finish : Query → Prop)
    (q : Query) (h : unlinked k) : stageBy k free start finish q = .other := by
  cases k <;> simp [unlinked, stageBy] at h ⊢

theorem ordinary (free start finish : Query → Prop) (q : Query) (h : unlinked (classifyQuery q)) :
    stage free start finish q = .other :=
  no_link _ free start finish q h

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks
