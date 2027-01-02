import Alias29ColumnMessage
import Alias29TreePackets
import Alias29PkQueries
import ChainDigitCode
import FoldRoundCode
import VerificationLeafPacket

/-!
# The packet classes of 2,752 hash queries (A38 M9, part 1a)

Statement.

* `PacketKind` and `classifyQuery q` (as in A40 §4.3): a framed message query (`frame q`) is
  `.framed`; a multi-block query is `.other`; otherwise the class is read from the first two
  64-bit words `w0`, `w1` by `classifyWords w0 w1`: tag `w0 % 256`, kind `w0 / 256 % 16`,
  layer `w0 / 4096 % 16`. Tag 231: ring quarter / half / unary (by the degree and row fields
  of `w1`); tag 1: `.prf`; tag 4: `.offer`; tag 0: the public-key merge (`w0 = 0x80003200`) and
  repeats (`w0 % 2^33 = 0x80003a00`), owner root (kind 5), owner Merkle (kind 6), and for
  layers below 4 the WOTS chain step (kind 0), first leaf call (kind 1), second leaf call
  (kind 9) and hypertree Merkle join (kind 2).
* `frame_none`: a single-block query whose first word is not 3 is not framed; `classify_mk`:
  for such a query `mkQuery 1 _ w`, `classifyQuery = classifyWords (w 0) (w 1)`.
* The constructors on main land in their class:
  - `classify_msg`: `msg r m` is `.framed`;
  - `classify_merge`, `classify_repeat`: `Pk.merge p` is `.pkMerge`, `Pk.repeatQ j a` is
    `.pkRepeat0` for `j = 0` and `.pkRepeat1` for `j = 1`;
  - `classify_chain`, `classify_fold`: the verifier's chain step `ChainDigit.Address.query` and
    folded step `FoldRound.Address.query` at layer `< 4`, step `< 128`, are
    `.wotsChain layer tree leaf digit step` (fields reduced as in the header);
  - `classify_input`, `classify_again`: the leaf packets `LeafDispatch.Packet.input` and
    `.again` are `.htLeafFirst` and `.htLeafAgain`;
  - `classify_circuit`: a one-block `wireCircuit` (tag 0) whose high-bit mask is below 8 (at
    most three nodes; `hiMaskOf_lt_pow` in Alias29TreeFold gives it), layer `< 4`,
    kind 0, 1, 9 or 2 (for kind 2 excluding the one header equal to `0x80003200`) is the
    corresponding class.

What is tied to the image: the header fields are those of the constructors named above (on
main). Not here: the link from the classes to `LocalKey` and the rate rows.
-/

namespace Alias29.U2752.PacketClassifier
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg frame_eq)
set_option autoImplicit false

inductive PacketKind where
  | framed
  | ringQuarter
  | ringHalf
  | ringUnary
  | prf
  | offer (layer : Nat)
  | pkMerge
  | pkRepeat0
  | pkRepeat1
  | bgsOwnerRoot (idx : Nat)
  | bgsMerkle (height idx : Nat)
  | wotsChain (layer tree leaf digit step : Nat)
  | htLeafFirst (layer tree leaf : Nat)
  | htLeafAgain (layer tree leaf : Nat)
  | htMerkle (layer tree idx height nonce : Nat)
  | other
  deriving DecidableEq, Repr

/-- The class of a single-block, unframed query from its first two words. -/
def classifyWords (w0 w1 : Nat) : PacketKind :=
  let tag := w0 % 256
  let kind := w0 / 256 % 16
  let layer := w0 / 4096 % 16
  if tag = 231 then
    let deg1 := w1 / 2^8 % 64
    let row := w1 / 2^26 % 64
    if deg1 = 8 ∧ row = 1 then .ringQuarter
    else if deg1 = 8 ∧ row = 0 then .ringHalf
    else if 1 ≤ deg1 ∧ deg1 ≤ 7 ∧ row < 2 then .ringUnary
    else .other
  else if tag = 1 then .prf
  else if tag = 4 then .offer (layer % 4)
  else if tag = 0 then
    if w0 = 0x80003200 then .pkMerge
    else if w0 % 2^33 = 0x80003a00 then
      if w0 / 2^33 % 2 = 0 then .pkRepeat0 else .pkRepeat1
    else if kind = 5 then .bgsOwnerRoot (w0 / 65536 % 4096)
    else if kind = 6 then .bgsMerkle (w0 / 2^28 % 32) (w0 / 65536 % 4096)
    else if kind = 0 ∧ layer < 4 then
      .wotsChain layer w1 (w0 / 65536 % 4096) (w0 / 2^28 % 32) (w0 / 2^33 % 128)
    else if kind = 1 ∧ layer < 4 then .htLeafFirst layer w1 (w0 / 65536 % 4096)
    else if kind = 9 ∧ layer < 4 then .htLeafAgain layer w1 (w0 / 65536 % 4096)
    else if kind = 2 ∧ layer < 4 then
      .htMerkle layer w1 (w0 / 65536 % 4096) (w0 / 2^28 % 32) (w0 / 2^33 % 128)
    else .other
  else .other

open scoped Classical in
noncomputable def classifyQuery (q : Query) : PacketKind :=
  if (frame q).isSome then .framed
  else if q.1 ≠ 0 then .other
  else classifyWords (unpackWord q.2 0).toNat (unpackWord q.2 1).toNat

theorem frame_none (w : Nat → BitVec 64) (h : (w 0).toNat ≠ 3) :
    frame (mkQuery 1 (by decide) w) = none := by
  cases e : frame (mkQuery 1 (by decide) w) with
  | none => rfl
  | some p =>
    exfalso
    have m := frame_eq.mp e
    have a := query_word 1 (by decide) (Short2755.Primary.RootGame.Alias29.External.Projection.words p.1 p.2)
      (j := 0) (by decide)
    have b := query_word 1 (by decide) w (j := 0) (by decide)
    unfold msg at m
    rw [m] at a
    rw [a] at b
    exact h (by rw [← b]; rfl)

theorem classify_mk (w : Nat → BitVec 64) (h : (w 0).toNat ≠ 3) :
    classifyQuery (mkQuery 1 (by decide) w) = classifyWords (w 0).toNat (w 1).toNat := by
  unfold classifyQuery
  rw [frame_none w h, query_word 1 (by decide) w (by decide),
    query_word 1 (by decide) w (by decide)]
  rfl

theorem classify_msg (r : ZMod (2^92)) (m : Message) : classifyQuery (msg r m) = .framed := by
  unfold classifyQuery
  rw [Short2755.Primary.RootGame.Alias29.External.Projection.frame_msg]
  rfl

theorem classify_merge (p : Alias29.Images.Startup.Node × Alias29.Images.Startup.Node) :
    classifyQuery (Alias29.Images.Pk.merge p) = .pkMerge := by
  unfold Alias29.Images.Pk.merge
  rw [classify_mk _ (by show (2147496448 : BitVec 64).toNat ≠ 3; decide)]
  show classifyWords 2147496448 0 = _
  decide

theorem classify_repeat (a : BitVec 256) :
    classifyQuery (Alias29.Images.Pk.repeatQ 0 a) = .pkRepeat0 ∧
      classifyQuery (Alias29.Images.Pk.repeatQ 1 a) = .pkRepeat1 := by
  unfold Alias29.Images.Pk.repeatQ
  refine ⟨?_, ?_⟩
  · rw [classify_mk _ (by show (Alias29.Images.Pk.header 0).toNat ≠ 3; decide)]
    show classifyWords 2147498496 0 = _
    decide
  · rw [classify_mk _ (by show (Alias29.Images.Pk.header 1).toNat ≠ 3; decide)]
    show classifyWords 10737433088 0 = _
    decide

/-- A tag-0 header with the given fields, as a number. -/
theorem words_tag0 {w0 kind layer idx1 idx2 step hb : Nat}
    (e : w0 = kind * 2^8 + layer * 2^12 + idx1 * 2^16 + idx2 * 2^28 + step * 2^33 + hb * 2^40)
    (hk : kind < 16) (hl : layer < 4) (h1 : idx1 < 4096) (h2 : idx2 < 32) (hs : step < 128)
    (hb' : hb < 8) (kinds : kind = 0 ∨ kind = 1 ∨ kind = 9 ∨ kind = 2)
    (nm : kind = 2 → w0 ≠ 0x80003200) (w1 : Nat) :
    classifyWords w0 w1 =
      if kind = 0 then .wotsChain layer w1 idx1 idx2 step
      else if kind = 1 then .htLeafFirst layer w1 idx1
      else if kind = 9 then .htLeafAgain layer w1 idx1
      else .htMerkle layer w1 idx1 idx2 step := by
  have t0 : w0 % 256 = 0 := by subst e; omega
  have kd : w0 / 256 % 16 = kind := by subst e; omega
  have ly : w0 / 4096 % 16 = layer := by subst e; omega
  have i1 : w0 / 65536 % 4096 = idx1 := by subst e; omega
  have i2 : w0 / 2^28 % 32 = idx2 := by subst e; omega
  have st : w0 / 2^33 % 128 = step := by subst e; omega
  have nr : ¬ (w0 % 8589934592 = 2147498496) := by subst e; omega
  have nm' : kind ≠ 2 → ¬ (w0 = 2147496448) := by intro hk2; subst e; omega
  unfold classifyWords
  simp only [t0, kd, ly, i1, i2, st]
  rcases kinds with rfl | rfl | rfl | rfl
  · simp [nm' (by decide), nr, hl]
  · simp [nm' (by decide), nr, hl]
  · simp [nm' (by decide), nr, hl]
  · have := nm rfl
    simp [show ¬ (w0 = 2147496448) from this, nr, hl]

theorem classify_chain (p : Alias29.U2752.ChainDigit.Address) (st : Nat) (x : BitVec 129)
    (hl : p.layer < 4) (hs : st < 128) :
    classifyQuery (p.query st x) =
      .wotsChain p.layer (p.tree % 2^64) (p.leaf % 4096) (p.digit % 32) st := by
  have hx : Alias29.U2752.ChainDigit.high x < 2 := by
    unfold Alias29.U2752.ChainDigit.high; split <;> omega
  have e : (p.words st x 0).toNat = 0 * 2^8 + p.layer * 2^12 + p.leaf % 4096 * 2^16 +
      p.digit % 32 * 2^28 + st * 2^33 + Alias29.U2752.ChainDigit.high x * 2^40 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Alias29.U2752.ChainDigit.Address.low,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show Alias29.U2752.ChainDigit.high x < 2^24 by omega),
      Nat.mod_eq_of_lt (show p.layer < 16 by omega)]
    have : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have : p.digit % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Alias29.U2752.ChainDigit.Address.query
  rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hs (by omega) (Or.inl rfl) (fun h => absurd h (by decide))]
  simp only [if_true]
  rfl

theorem classify_fold (p : Alias29.U2752.FoldRound.Address) (st : Nat) (x : BitVec 129)
    (t : Alias29.U2752.FoldRound.Pair) (hl : p.layer < 4) (hs : st < 128) :
    classifyQuery (p.query st x t) =
      .wotsChain p.layer (p.tree % 2^64) (p.leaf % 4096) (p.digit % 32) st := by
  have h1 : Alias29.U2752.FoldRound.high x < 2 := by
    unfold Alias29.U2752.FoldRound.high; split <;> omega
  have h2 : Alias29.U2752.FoldRound.high t.1 < 2 := by
    unfold Alias29.U2752.FoldRound.high; split <;> omega
  have h3 : Alias29.U2752.FoldRound.high t.2 < 2 := by
    unfold Alias29.U2752.FoldRound.high; split <;> omega
  have e : (p.words st x t 0).toNat = 0 * 2^8 + p.layer * 2^12 + p.leaf % 4096 * 2^16 +
      p.digit % 32 * 2^28 + st * 2^33 +
      (Alias29.U2752.FoldRound.high x + 2 * Alias29.U2752.FoldRound.high t.1 +
        4 * Alias29.U2752.FoldRound.high t.2) * 2^40 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Alias29.U2752.FoldRound.Address.low, Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt (show Alias29.U2752.FoldRound.high x + 2 * Alias29.U2752.FoldRound.high t.1 +
        4 * Alias29.U2752.FoldRound.high t.2 < 2^24 by omega),
      Nat.mod_eq_of_lt (show p.layer < 16 by omega)]
    have : p.leaf % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have : p.digit % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Alias29.U2752.FoldRound.Address.query
  rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hs (by omega) (Or.inl rfl) (fun h => absurd h (by decide))]
  simp only [if_true]
  rfl

theorem classify_input (p : Alias29.U2752.LeafDispatch.Packet) :
    classifyQuery (mkQuery 1 le_rfl p.input) =
      .htLeafFirst p.layer.val p.tree.toNat p.leaf.val := by
  have hx : ∀ y, Alias29.U2752.LeafDispatch.hi y < 2 := fun y => by
    unfold Alias29.U2752.LeafDispatch.hi; split <;> omega
  have := hx p.x; have := hx p.y; have := hx p.z
  have hl := p.layer.isLt
  have hf := p.leaf.isLt
  have e : (p.input 0).toNat = 1 * 2^8 + p.layer.val * 2^12 + p.leaf.val * 2^16 + 0 * 2^28 +
      0 * 2^33 + (Alias29.U2752.LeafDispatch.hi p.x + 2 * Alias29.U2752.LeafDispatch.hi p.y +
        4 * Alias29.U2752.LeafDispatch.hi p.z) * 2^40 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Alias29.U2752.LeafDispatch.Packet.head, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl hf (by decide) (by decide)
    (by omega) (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))]
  rfl

theorem classify_again (p : Alias29.U2752.LeafDispatch.Packet) (a : BitVec 256) :
    classifyQuery (mkQuery 1 le_rfl (p.again a)) =
      .htLeafAgain p.layer.val p.tree.toNat p.leaf.val := by
  have hl := p.layer.isLt
  have hf := p.leaf.isLt
  have e : (p.again a 0).toNat = 9 * 2^8 + p.layer.val * 2^12 + p.leaf.val * 2^16 + 0 * 2^28 +
      0 * 2^33 + 0 * 2^40 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Alias29.U2752.LeafDispatch.Packet.head, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [classify_mk _ (by rw [e]; omega), words_tag0 e (by decide) hl hf (by decide) (by decide)
    (by decide) (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))]
  rfl

theorem classify_circuit (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Alias29.Images.FieldTree.Node) (hm : Alias29.Images.FieldTree.hiMaskOf nodes < 8)
    (hl : layer < 4) (h1 : idx1 < 4096) (h2 : idx2 < 32) (hs : step < 128)
    (kinds : kind = 0 ∨ kind = 1 ∨ kind = 9 ∨ kind = 2)
    (nm : kind = 2 → ¬(layer = 3 ∧ idx1 = 0 ∧ idx2 = 8 ∧ step = 0 ∧
      Alias29.Images.FieldTree.hiMaskOf nodes = 0)) :
    classifyQuery (Alias29.Images.FieldTree.wireCircuit 1 (by decide) kind layer word1 idx1 idx2
      step nodes) =
      if kind = 0 then .wotsChain layer (word1 % 2^64) idx1 idx2 step
      else if kind = 1 then .htLeafFirst layer (word1 % 2^64) idx1
      else if kind = 9 then .htLeafAgain layer (word1 % 2^64) idx1
      else .htMerkle layer (word1 % 2^64) idx1 idx2 step := by
  have hk : kind < 16 := by omega
  have e : (Alias29.Images.FieldTree.packHdr0 Alias29.Images.FieldTree.TAG_CIRCUIT kind layer idx1
      idx2 step (Alias29.Images.FieldTree.hiMaskOf nodes)).toNat =
      kind * 2^8 + layer * 2^12 + idx1 * 2^16 + idx2 * 2^28 + step * 2^33 +
        Alias29.Images.FieldTree.hiMaskOf nodes * 2^40 := by
    unfold Alias29.Images.FieldTree.packHdr0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show layer < 16 by omega),
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt (show Alias29.Images.FieldTree.hiMaskOf nodes < 2^24 by omega)]
    simp only [Alias29.Images.FieldTree.TAG_CIRCUIT]
    omega
  unfold Alias29.Images.FieldTree.wireCircuit
  rw [classify_mk _ (by simp only [if_true]; rw [e]; omega)]
  simp only [if_true, show (1 : Nat) ≠ 0 by decide, if_false]
  rw [e, words_tag0 rfl hk hl h1 h2 hs hm kinds (fun h2' => by intro h; apply nm h2'; omega),
    BitVec.toNat_ofNat]

end Alias29.U2752.PacketClassifier
