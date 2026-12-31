import SignLogOwnerReturn2752
import SignOwnerWalk

/-! The normalized owner starts after the earlier path calls. Its
untouched slots may be zero. No earlier execution witness is required. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.HT3 (low high value word)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {k : Fin 4} {r : ℕ} {ps : Lower.Pairs} {s t : MachineState}

def Stored (k : Fin 4) (s : MachineState) :=
  ∀ j, j < ownerStart k → ∃ x : Fin (2^104 * Verifier.pathRadix (Wire.pathMod k (slot j))),
    words s (addr (slot j)) = (low x.val,high x.val)

theorem stored_zero (zero : ∀ j, j < ownerStart k → words s (addr (slot j)) = (0,0)) :
    Stored k s := by
  intro j hj
  have pos := (Wire.pathField k (slot j) 0 (by decide)).isLt
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [zero j hj]
  simp [low, high, word]

def Siblings (k : Fin 4) (r : ℕ) (ps : Lower.Pairs) (s : MachineState) :=
  ∀ q, q ≤ OwnerPath.top (owner k) →
    value (ownerNode k r ps s q).1 (ownerNode k r ps s q).2 < 131 * 2^120

theorem stored_slot (out : OwnerPath.Output (owner k) r (ownerStart k) ps s t)
    (prior : Stored k s) (small : Siblings k r ps s) (i : Fin 36) :
    ∃ x : Fin (2^104 * Verifier.pathRadix (Wire.pathMod k i)),
      words t (addr i) = (low x.val,high x.val) := by
  by_cases early : 35-i.val < ownerStart k
  · obtain ⟨x,hx⟩ := prior _ early
    have eq := (owner_keeps out _ early).trans hx
    rw [← slot_inverse i]
    exact ⟨x,eq⟩
  let q := 35-i.val-ownerStart k
  have hq : q ≤ OwnerPath.top (owner k) := by
    have totalSize := total k
    unfold OwnerPath.height at totalSize
    dsimp only [q]
    omega
  have idx : slot (ownerStart k+q) = i := by
    rw [show ownerStart k+q = 35-i.val by dsimp only [q]; omega,slot_inverse]
  have raw := owner_strip out hq
  dsimp only at raw
  rw [idx] at raw
  exact ⟨Wire.pathField k i _ (small q hq),raw.trans (encoded_field k i _ _ (small q hq))⟩

theorem stored_typed
    (entry : OwnerCodec.Returned (owner k) r (ownerStart k) ps s)
    (prior : Stored k s) (small : Siblings k r ps s)
    (z : ZeroPads s) (ready : Reveal.Opening.Ready (OwnerCodec.tip r ps s))
    (prof : s.getMem 0x1900 = HT3.word k.val)
    {head : OwnerCodec.Head} (common : head.agrees r ps s) : Typed s := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  have pads : ZeroPads u := by
    intro i
    have room : ownerStart k + OwnerPath.height (owner k) ≤ 38 := by rw [total]; decide
    exact (OwnerCodec.pad (i := 144+i.val) out room (by omega)).trans (z i)
  choose path eq using stored_slot out prior small
  have tail (i : Fin 36) : (OwnerCodec.pathField (owner k) r ps s (144+i.val)).toNat =
      (path i).val := by
    rw [← OwnerCodec.afterPath out (total _) (by omega)]
    exact triple pads (eq i) (lt_of_lt_of_le (path i).isLt (field_size _ _))
  exact ⟨_,_,_,_,k,head.attach path,entry,total _,ready,prof,OwnerCodec.Head.join common tail⟩

#print axioms stored_zero
#print axioms stored_slot
#print axioms stored_typed
end Alias29.U2752.Signer.Scan.PathWire
