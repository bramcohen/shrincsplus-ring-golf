import Uniform2752OfferClass

/-! ReaderPlacementDesign2752 §2. The classifier handles the public
key exceptions before ordinary tree packets. Judge layers come from
bits 8 through 11 of the first word, not the leaf field. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2752.PacketClassifier Alias29.U2752.OfferClass
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] frame

def chainKind : PacketKind → Prop
  | .wotsChain .. => True
  | _ => False

def treeKind : PacketKind → Prop
  | .pkMerge | .pkRepeat0 | .pkRepeat1 | .htLeafFirst .. | .htLeafAgain .. | .htMerkle .. => True
  | _ => False

def upperTag (w : ℕ) :=
  (w % 256 = 0 ∧ w % 4096 ≠ 1280 ∧ w % 4096 ≠ 1536) ∨
  (w % 256 = 4 ∧ w % 4096 ≠ 4)

theorem class_tag (w v : ℕ)
    (h : chainKind (classifyWords w v) ∨ treeKind (classifyWords w v)) :
    upperTag w := by
  left
  have hz : w % 256 = 0 := by
    by_contra he
    by_cases hr : w % 256 = 231
    · simp only [classifyWords, hr, if_true] at h
      repeat' split at h
      all_goals simp [chainKind, treeKind] at h
    · by_cases ha : w % 256 = 1
      · simp [classifyWords, ha, chainKind, treeKind] at h
      by_cases hb : w % 256 = 4
      · simp [classifyWords, hb, chainKind, treeKind] at h
      simp [classifyWords, hr, ha, hb, he, chainKind, treeKind] at h
  refine ⟨hz, ?_, ?_⟩
  · intro e
    have t : w / 256 % 16 = 5 := by omega
    have a : w ≠ 0x80003200 := by omega
    have b : w % 8589934592 ≠ 0x80003a00 := by omega
    simp [classifyWords, hz, a, b, t, chainKind, treeKind] at h
  · intro e
    have t : w / 256 % 16 = 6 := by omega
    have a : w ≠ 0x80003200 := by omega
    have b : w % 8589934592 ≠ 0x80003a00 := by omega
    simp [classifyWords, hz, a, b, t, chainKind, treeKind] at h

theorem word_zero (q : Query) :
    (unpackWord q.2 0).toNat = q.2.toNat % 2^64 := by
  simp [unpackWord, BitVec.extractLsb'_toNat]

theorem of_word (q : Query) (h : upperTag (unpackWord q.2 0).toNat) : upperTag q.2.toNat := by
  rw [word_zero] at h
  simpa only [upperTag, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64),
    Nat.mod_mod_of_dvd _ (by norm_num : 4096 ∣ 2^64)] using h

theorem class_cell {q : Query} (h : chainKind (classifyQuery q) ∨ treeKind (classifyQuery q)) :
    q.1 = 0 ∧ upperTag q.2.toNat := by
  unfold classifyQuery at h
  split_ifs at h with hf hz
  · simp [chainKind, treeKind] at h
  · simp [chainKind, treeKind] at h
  · exact ⟨not_not.mp hz, of_word q (class_tag _ _ h)⟩

def upperOffer (q : Query) := ∃ o, offerOf q = some o ∧ 0 < o.layer

theorem offer_cell {q : Query} (h : upperOffer q) : q.1 = 0 ∧ upperTag q.2.toNat := by
  obtain ⟨o,e,ho⟩ := h
  unfold offerOf at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i hz
  refine ⟨not_not.mp hz, of_word q (.inr ?_)⟩
  unfold offerWords at e
  split at e
  · next hw =>
    cases e
    change 0 < (unpackWord q.2 0).toNat / 256 % 16 at ho
    exact ⟨hw.1, by omega⟩
  · contradiction

def upperCell (keep : Query → Prop) (q : Query) :=
  chainKind (classifyQuery q) ∨ (keep q ∧ (treeKind (classifyQuery q) ∨ upperOffer q))

theorem upper_header {keep : Query → Prop} {q : Query} (h : upperCell keep q) :
    q.1 = 0 ∧ upperTag q.2.toNat := by
  rcases h with a | ⟨_,b|c⟩
  · exact class_cell (.inl a)
  · exact class_cell (.inr b)
  · exact offer_cell c

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
