import ReaderVerifierRelease2752
import SignLogActualSiblings2752

/-! Range transfer for the numeric reconstruction in R9aFields2752. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.PathWire.Selected
open scoped Classical
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Fields)
open OwnerFinish (Ranges)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem cursors : ∀ k : Fin 4,
    180 - topCount k = 173 + k.val / 2 ∧
    180 - start k .ht1 = 165 + k.val / 2 ∧
    180 - start k .ht0 = 156 + k.val % 2 + k.val / 2 ∧
    180 - ownerStart k = 148 + k.val % 2 + k.val / 2 ∧
    180 - ownerStart k - OwnerPath.height (owner k) = 144 := by
  decide

def render (k : Fin 4) (v : ℕ → ℕ) (o : Opp) : Option (ShrincsGolf.Bytes 2752) :=
  if hv : Ranges v then some (Wire.pack (hv.head.attach (o.fields k))) else none

theorem numeric {v u : ℕ → ℕ} (hu : Ranges u)
    (eq : ∀ j, j < 144 → v j = u j) (k : Fin 4) (o : Opp) :
    ∃ w : Wire.Sig2752 k, render k v o = some (Wire.pack w) ∧
      Fields w (hu.head.attach (o.fields k)) := by
  have hv : Ranges v := by
    constructor
    · rw [eq 0 (by decide)]; exact hu.salt
    · rw [eq 1 (by decide)]; exact hu.guard
    · intro j
      rw [eq (2+j.val) (by omega)]
      exact hu.marks j
    · rw [eq 133 (by decide)]; exact hu.lastTip
    · intro j
      rw [eq (134+j.val) (by omega)]
      exact hu.leafNonce j
    · rw [eq 138 (by decide)]; exact hu.ringNonce
    · rw [eq 139 (by decide)]; exact hu.top
    · intro j
      rw [eq (140+j.val) (by omega)]
      exact hu.leaf j
  refine ⟨hv.head.attach (o.fields k),dif_pos hv,?_⟩
  exact ⟨eq 0 (by decide),eq 1 (by decide),
    fun j _ => eq (2+j.val) (by omega),fun j _ => eq (2+j.val) (by omega),
    eq 133 (by decide),fun j => eq (134+j.val) (by omega),eq 138 (by decide),
    eq 139 (by decide),fun j => eq (140+j.val) (by omega),fun _ => rfl⟩

#print axioms cursors
#print axioms numeric
end Alias29.U2752.Signer.Scan.PathWire.Selected
end
