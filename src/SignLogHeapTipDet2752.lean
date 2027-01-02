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
