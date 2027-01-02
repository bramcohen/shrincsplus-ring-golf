import SignLogHeapRuleTip2752
import Alias29PkCalls

/-!
The tip of the paid traversal as a function of the logical heap (deterministic restatement, see
`docs/reduction/LowerSearchDet2752.md`).

At a tip word every packet word, the reply and the emitted query list depend on the machine state
only through the fields `Realizes` fixes. This module names those functions of `(l, I, h, H)`:

* `tipLeaf l H`: the input triple of the active frame, `LowerFrames.leafIndex l H.active`.
* `tipHeaderH l I H`: the header word (frame header, record count as nonce at bit 33, the high
  words of the three triple elements at bits 40, 41, 42).
* `tipWordsH l I H`: the eight packet words (header, tree, the six low triple words).
* `tipAnswerH l I h H`: the reduced reply, `Tip.reply` of the first answer.
* `tipCallsH l I h H`: the packet query, then at HT1 and HT2 the second query.

Main results, for `a : TipAt l I H s`:

* `TipAt.words`: `TopHash.tipWords s = tipWordsH l I H` (and `TipAt.header` for word zero).
* `TipAt.answer`: `Tip.Draw.answer l h s = tipAnswerH l I h H`.
* `TipAt.calls`: `PathWindow.tipCalls l h s = tipCallsH l I h H`.

Hypotheses: none beyond `TipAt` (which `TipAt.of_case` produces at every `tip` phase).
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr seekPC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s : MachineState} {h : Hash}

/-- The input triple of the active tip frame. -/
def tipLeaf (l : Layer) (H : Heap) : ℕ := LowerFrames.leafIndex l H.active

/-- The header word of the tip packet, from the logical heap. -/
def tipHeaderH (l : Layer) (I : Inputs) (H : Heap) : Word :=
  LowerFrames.header l H.active (LowerFrames.origin l H.active) (LowerFrames.level l H.active) |||
  (w H.top.recs.length <<< (33 : Nat)) |||
  (I.triple (tipLeaf l H) 2 <<< (40 : Nat)) |||
  (I.triple (tipLeaf l H) 5 <<< (41 : Nat)) |||
  (I.triple (tipLeaf l H) 8 <<< (42 : Nat))

/-- The eight words of the tip packet, from the logical heap. -/
def tipWordsH (l : Layer) (I : Inputs) (H : Heap) : ℕ → Word
  | 0 => tipHeaderH l I H
  | 1 => I.tree
  | 2 => I.triple (tipLeaf l H) 0
  | 3 => I.triple (tipLeaf l H) 1
  | 4 => I.triple (tipLeaf l H) 3
  | 5 => I.triple (tipLeaf l H) 4
  | 6 => I.triple (tipLeaf l H) 6
  | 7 => I.triple (tipLeaf l H) 7
  | _ => 0

/-- The reduced reply of the tip, from the logical heap. -/
def tipAnswerH (l : Layer) (I : Inputs) (h : Hash) (H : Heap) : BitVec 256 :=
  Signer.Scan.Attached.Route.LowerCall.Tip.reply l h (tipHeaderH l I H) I.tree
    (h (TopHash.packet (tipWordsH l I H)))

/-- The second query of a tip at HT1 and HT2. -/
def extraH (l : Layer) (hd tr : Word) (a : BitVec 256) : List Query :=
  match l with
  | .ht0 => []
  | _ => [Signer.Scan.Attached.Route.LowerCall.Tip.query hd tr a]

/-- The queries of one tip, from the logical heap. -/
def tipCallsH (l : Layer) (I : Inputs) (h : Hash) (H : Heap) : List Query :=
  TopHash.packet (tipWordsH l I H) ::
    extraH l (tipHeaderH l I H) I.tree (h (TopHash.packet (tipWordsH l I H)))

section TipAddress
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)

def tipBaseKind (l : Layer) : ℕ := choose l 0x100 0x1100 0x2100

private def tipCallKind (l : Layer) (again : Bool) : ℕ :=
  tipBaseKind l + if again then 2048 else 0

private theorem tipCallKind_lt (l : Layer) (again : Bool) : tipCallKind l again < 2 ^ 16 := by
  cases l <;> cases again <;> decide

private theorem leaf_index_lt_1024 (l : Layer) {frame : ℕ} (leaf : count l / 2 ≤ frame)
    (bound : frame < count l) : LowerFrames.leafIndex l frame < 1024 := by
  have size := LowerFrames.leafIndex_lt leaf bound
  have maximum := LowerFrames.count_le l
  omega

private theorem leaf_index_injective (l : Layer) {x y : ℕ}
    (xleaf : count l / 2 ≤ x) (xbound : x < count l)
    (yleaf : count l / 2 ≤ y) (ybound : y < count l)
    (eq : LowerFrames.leafIndex l x = LowerFrames.leafIndex l y) : x = y := by
  cases l <;> simp only [LowerFrames.leafIndex, LowerFrames.cut, count, choose] at * <;>
    split_ifs at eq <;> omega

theorem tip_header_low40 (l : Layer) (I : Inputs) (H : Heap)
    (leaf : count l / 2 ≤ H.active) (bound : H.active < count l)
    (rank : H.top.recs.length < 128) :
    (tipHeaderH l I H).toNat % 2 ^ 40 =
      tipBaseKind l + LowerFrames.leafIndex l H.active * 2 ^ 16 + H.top.recs.length * 2 ^ 33 := by
  let index := LowerFrames.leafIndex l H.active
  let next := H.top.recs.length
  let kind := tipBaseKind l
  have indexSmall : index < 1024 := leaf_index_lt_1024 l leaf bound
  have nextSmall : next < 128 := rank
  have kindSmall : kind < 2 ^ 16 := by cases l <;> decide
  have baseHeader : LowerFrames.header l H.active (LowerFrames.origin l H.active)
      (LowerFrames.level l H.active) = (w index <<< (16 : ℕ)) ||| w kind := by
    unfold LowerFrames.header
    rw [if_neg (not_lt_of_ge leaf), LowerFrames.leaf_index leaf bound]
    cases l <;> rfl
  have high40 (a : ℕ) : (a * 2 ^ 40 % 2 ^ 64) % 2 ^ 40 = 0 := by omega
  have high41 (a : ℕ) : (a * 2 ^ 41 % 2 ^ 64) % 2 ^ 40 = 0 := by omega
  have high42 (a : ℕ) : (a * 2 ^ 42 % 2 ^ 64) % 2 ^ 40 = 0 := by omega
  have indexBits : (index % 2 ^ 64 * 2 ^ 16 % 2 ^ 64) % 2 ^ 40 = index * 2 ^ 16 := by omega
  have kindBits : (kind % 2 ^ 64) % 2 ^ 40 = kind := by omega
  have rankBits : (next % 2 ^ 64 * 2 ^ 33 % 2 ^ 64) % 2 ^ 40 = next * 2 ^ 33 := by omega
  change (tipHeaderH l I H).toNat % 2 ^ 40 = kind + index * 2 ^ 16 + next * 2 ^ 33
  unfold tipHeaderH
  rw [baseHeader]
  change (((w index <<< (16 : ℕ)) ||| w kind) ||| (w next <<< (33 : ℕ)) |||
    (I.triple (tipLeaf l H) 2 <<< (40 : ℕ)) ||| (I.triple (tipLeaf l H) 5 <<< (41 : ℕ)) |||
    (I.triple (tipLeaf l H) 8 <<< (42 : ℕ))).toNat % 2 ^ 40 =
      kind + index * 2 ^ 16 + next * 2 ^ 33
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.or_mod_two_pow, Nat.shiftLeft_eq,
    w, BitVec.toNat_ofNat, high40, high41, high42, Nat.or_zero, indexBits, kindBits, rankBits]
  have low : (index * 2 ^ 16 ||| kind) = kind + index * 2 ^ 16 := by
    rw [Nat.or_comm]
    simpa only [Nat.shiftLeft_eq] using
      (nat_lor_eq_add_of_shift (a := kind) (b := index) (k := 16) kindSmall)
  rw [low]
  simpa only [Nat.shiftLeft_eq] using
    (nat_lor_eq_add_of_shift (a := kind + index * 2 ^ 16) (b := next) (k := 33) (by omega))

private theorem second_tip_tag_value (header : Word) :
    (Signer.Scan.Attached.Route.LowerCall.Tip.tag header).toNat =
      header.toNat % 2 ^ 40 + 2048 := by
  rw [Signer.Scan.Attached.Route.LowerCall.Tip.tag, BitVec.toNat_add,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((header.toNat * 2 ^ 24 % 2 ^ 64) / 2 ^ 24 + 2048) % 2 ^ 64 =
    header.toNat % 2 ^ 40 + 2048
  omega

/-- The first packet, or the dependent second packet formed from the first answer. -/
def lowerTipPacket (l : Layer) (I : Inputs) (H : Heap) (again : Bool) (answer : BitVec 256) : Query :=
  if again then Signer.Scan.Attached.Route.LowerCall.Tip.query (tipHeaderH l I H) I.tree answer
  else TopHash.packet (tipWordsH l I H)

private def tipWord40 (q : Query) : ℕ := (unpackWord q.2 0).toNat % 2 ^ 40

private theorem lower_tip_word40 (l : Layer) (I : Inputs) (H : Heap) (again : Bool)
    (answer : BitVec 256) (leaf : count l / 2 ≤ H.active) (bound : H.active < count l)
    (rank : H.top.recs.length < 128) :
    tipWord40 (lowerTipPacket l I H again answer) =
      tipCallKind l again + LowerFrames.leafIndex l H.active * 2 ^ 16 + H.top.recs.length * 2 ^ 33 := by
  have fields := tip_header_low40 l I H leaf bound rank
  cases again with
  | false =>
    change (unpackWord (TopHash.packet (tipWordsH l I H)).2 0).toNat % 2 ^ 40 = _
    rw [TopHash.packet, query_word 1 (by decide) _ (by decide)]
    exact fields
  | true =>
    change (unpackWord (Signer.Scan.Attached.Route.LowerCall.Tip.query
      (tipHeaderH l I H) I.tree answer).2 0).toNat % 2 ^ 40 = _
    rw [Signer.Scan.Attached.Route.LowerCall.Tip.query, query_word 1 (by decide) _ (by decide)]
    change (Signer.Scan.Attached.Route.LowerCall.Tip.tag (tipHeaderH l I H)).toNat % 2 ^ 40 = _
    rw [second_tip_tag_value, fields]
    have indexSmall := leaf_index_lt_1024 l leaf bound
    have kindSmall : tipBaseKind l + 2048 < 2 ^ 16 := tipCallKind_lt l true
    rw [Nat.mod_eq_of_lt (by omega)]
    change tipBaseKind l + LowerFrames.leafIndex l H.active * 2 ^ 16 + H.top.recs.length * 2 ^ 33 +
      2048 = (tipBaseKind l + 2048) + LowerFrames.leafIndex l H.active * 2 ^ 16 +
        H.top.recs.length * 2 ^ 33
    omega

theorem lower_tip_packet_kind (l : Layer) (I : Inputs) (H : Heap) (again : Bool)
    (answer : BitVec 256) (leaf : count l / 2 ≤ H.active) (bound : H.active < count l)
    (rank : H.top.recs.length < 128) :
    (unpackWord (lowerTipPacket l I H again answer).2 0).toNat % 2 ^ 16 =
      tipBaseKind l + (if again then 2048 else 0) := by
  have word := congrArg (fun n : ℕ => n % 2 ^ 16) (lower_tip_word40 l I H again answer leaf bound rank)
  unfold tipWord40 at word
  have small := tipCallKind_lt l again
  change (unpackWord (lowerTipPacket l I H again answer).2 0).toNat % 2 ^ 16 =
    tipCallKind l again
  omega

/-- Lower-tip packet equality fixes the physical frame, ordinal, and first/second tag. -/
theorem lower_tip_packet_injective (l : Layer) {I J : Inputs} {H G : Heap} {again again' : Bool}
    {answer answer' : BitVec 256} (hLeaf : count l / 2 ≤ H.active) (hBound : H.active < count l)
    (hRank : H.top.recs.length < 128) (gLeaf : count l / 2 ≤ G.active) (gBound : G.active < count l)
    (gRank : G.top.recs.length < 128)
    (eq : lowerTipPacket l I H again answer = lowerTipPacket l J G again' answer') :
    H.active = G.active ∧ H.top.recs.length = G.top.recs.length ∧ again = again' := by
  have word := congrArg tipWord40 eq
  rw [lower_tip_word40 l I H again answer hLeaf hBound hRank,
    lower_tip_word40 l J G again' answer' gLeaf gBound gRank] at word
  have kind1 := tipCallKind_lt l again
  have kind2 := tipCallKind_lt l again'
  have index1 := leaf_index_lt_1024 l hLeaf hBound
  have index2 := leaf_index_lt_1024 l gLeaf gBound
  have sameKind : tipCallKind l again = tipCallKind l again' := by omega
  have samePhase : again = again' := by
    cases l <;> cases again <;> cases again' <;>
      simp [tipCallKind, tipBaseKind, choose] at sameKind ⊢
  have sameIndex : LowerFrames.leafIndex l H.active = LowerFrames.leafIndex l G.active := by omega
  exact ⟨leaf_index_injective l hLeaf hBound gLeaf gBound sameIndex, by omega, samePhase⟩

#print axioms tip_header_low40
#print axioms lower_tip_packet_injective
#print axioms lower_tip_packet_kind
end TipAddress

theorem extraCalls_eq (l : Layer) (u : MachineState) (a : BitVec 256) :
    SignerLog.Scan.PathWindow.extraCalls l u a = extraH l (u.getReg .x9) (u.getMem 0x2008) a := by
  cases l <;> rfl

theorem leaves_eq (l : Layer) : count l / 2 = leaves l := by cases l <;> decide

theorem src_add {f : ℕ} (hf : f < 992) (k : ℕ) (hk : k < 9) (c : Word) (hc : c.toNat = 8 * k) :
    source f 0 + c = source f k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,hc]
  simp only [source,w,BitVec.toNat_ofNat]
  omega

theorem TipAt.leaf_lt (a : TipAt l I H s) : tipLeaf l H < leaves l := by
  rw [← leaves_eq]; exact LowerFrames.leafIndex_lt a.tip a.here.active.2

theorem TipAt.src (a : TipAt l I H s) (k : ℕ) (hk : k < 9) :
    s.getMem (source (tipLeaf l H) k) = I.triple (tipLeaf l H) k :=
  a.here.real.triples _ a.leaf_lt k hk

theorem TipAt.leaf_small (a : TipAt l I H s) : tipLeaf l H < 992 := by
  have := a.leaf_lt; revert this; cases l <;> simp [leaves,choose] <;> omega

theorem TipAt.at (a : TipAt l I H s) (k : ℕ) (hk : k < 9) (c : Word) (hc : c.toNat = 8 * k) :
    s.getMem (TopHash.triple s + c) = I.triple (tipLeaf l H) k := by
  rw [a.triple,show LowerFrames.leafIndex l H.active = tipLeaf l H from rfl,
    src_add a.leaf_small k hk c hc]
  exact a.src k hk

theorem TipAt.header (a : TipAt l I H s) : TopHash.tipHeader s = tipHeaderH l I H := by
  have st := (a.here.real.static H.active a.here.active.1 a.here.active.2).header
  unfold TopHash.tipHeader TopHash.header tipHeaderH
  rw [a.here.frame,st,a.nonce,a.at 2 (by omega) 16 rfl,a.at 5 (by omega) 40 rfl,
    a.at 8 (by omega) 64 rfl]

theorem TipAt.words (a : TipAt l I H s) : TopHash.tipWords s = tipWordsH l I H := by
  funext j
  match j with
  | 0 => exact a.header
  | 1 => exact a.here.real.tree
  | 2 => show s.getMem (TopHash.triple s) = _
         rw [← BitVec.add_zero (TopHash.triple s)]; exact a.at 0 (by omega) 0 rfl
  | 3 => exact a.at 1 (by omega) 8 rfl
  | 4 => exact a.at 3 (by omega) 24 rfl
  | 5 => exact a.at 4 (by omega) 32 rfl
  | 6 => exact a.at 6 (by omega) 48 rfl
  | 7 => exact a.at 7 (by omega) 56 rfl
  | _+8 => rfl

theorem TipAt.answer (a : TipAt l I H s) :
    Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s = tipAnswerH l I h H := by
  unfold Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer tipAnswerH
  rw [a.header,a.words,a.here.real.tree]

theorem TipAt.calls (a : TipAt l I H s) :
    SignerLog.Scan.PathWindow.tipCalls l h s = tipCallsH l I h H := by
  have r := a.ready
  have call := Signer.Scan.Attached.Route.LowerCall.Tip.Draw.issue r.pc r.tip
  have x9 : ∀ b : BitVec 256,
      (writeHash (TopHash.tipState s (LowerFrames.tipPC l)) b).getReg .x9 = TopHash.tipHeader s :=
    fun _ => rfl
  have tr : ∀ b : BitVec 256,
      (writeHash (TopHash.tipState s (LowerFrames.tipPC l)) b).getMem 0x2008 = I.tree := by
    intro b
    have d := call.ports.dst
    rw [Alias29.Images.Pk.writeHash_getMem_ne _ _ _ (by rw [d]; decide) (by rw [d]; decide) (by rw [d]; decide)
      (by rw [d]; decide),call.frame.tree,a.here.real.tree]
  unfold SignerLog.Scan.PathWindow.tipCalls tipCallsH
  simp only [extraCalls_eq,x9,tr,a.header,a.words]
  rw [a.words]

end Alias29.U2752.LogHeap.Logical
