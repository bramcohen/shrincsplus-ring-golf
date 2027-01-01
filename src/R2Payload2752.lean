import R2Lists2752
import Uniform2752ReaderDrawWords
import Uniform2752ReaderDrawInverse

/-! See R2Payload2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Uniform2752.GiveUp.LogRows.Orders (Causal FreshAt coupleEquiv coupleEquiv_fresh)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.GiveUp.LogRows.Orders (RootModel Upper Owner lowBits slotBucketOvf
  slot_bucket_le slot_repeatsCap RepeatsCap)
open ShrincsGolfCandidate.Match (pr pr_or pr_mono)
open Uniform2752.JoinTails (Fixed exponent any_short_le)
open Uniform2753.CountScreen.Rates (loss)
open Uniform2754.Shortage (profile)
variable {J V : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J} {i : Fin 4}
open Uniform2752.GiveUp.LogRows (payload)
open Uniform2752.GiveUp.LogRows.Orders (pack wire payload_pack oldWidth)
open Uniform2752.CountScreen (data newCT)
open Alias29.U2752.OfferClass (packet)

theorem payloadWords_injective : Function.Injective payloadWords := by
  intro x y e
  exact (read_payload x).symm.trans ((congrArg
    (fun f : Fin 4 → BitVec 64 => readFour (f 0) (f 1) (f 2) (f 3)) e).trans (read_payload y))

def toSigner : Equiv.Perm Index :=
  Equiv.ofBijective (fun j => payload.symm (payloadWords j))
    (Finite.injective_iff_bijective.mp (payload.symm.injective.comp payloadWords_injective))

theorem payload_reindex (j : Index) : payloadWords (toSigner.symm j) = payload j := by
  apply payload.symm.injective
  rw [payload.symm_apply_apply]
  exact toSigner.apply_symm_apply j

theorem q_draw_reindex (l b c : ℕ) (p : Tip × Tip) :
    q_draw l b c (toSigner.symm (pack p)) = packet l b c (wire p) := by
  rw [q_draw,payload_reindex,payload_pack]

theorem decode_reindex (d : Decode J) (v : J → Ans) (j : Index) :
    BitVec.ofFin ((d.split.equiv v).2 (toSigner.symm j)) = v (d.emb (toSigner.symm j)) := rfl

def wireLists (sp : DrawSplit J) (M : RootModel sp.N V i) (c : Fin (newCT i.val))
    (h : pr (fun v => flagged M (sp.equiv v).1) ≤ (loss i.val : ℝ)) :
    Lists i.val sp where
  carry := c
  short := flagged M
  pairs z ok := ((readerLists sp M c h).pairs z ok).trans toSigner.symm.toEmbedding
  bound := h

theorem wireLists_order (sp : DrawSplit J) (M : RootModel sp.N V i) (c : Fin (newCT i.val))
    (h : pr (fun v => flagged M (sp.equiv v).1) ≤ (loss i.val : ℝ))
    (z : sp.N → Ans) (ok : ¬ flagged M z) :
    List.ofFn (fun j => (wireLists sp M c h).pairs z ok j) =
      (((M.rootOf z).draws (oldWidth i.val)).take (data i.val).offers).map toSigner.symm := by
  rw [← readerLists_order sp M c h z ok,List.map_ofFn] <;> rfl

#print axioms wireLists

#print axioms payloadWords_injective
#print axioms payload_reindex
#print axioms q_draw_reindex
#print axioms decode_reindex
#print axioms wireLists_order
end Uniform2752.Reuse.Mask.LogRows
end
