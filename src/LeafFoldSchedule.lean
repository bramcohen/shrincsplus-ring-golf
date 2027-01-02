import LeafFoldRoute
import VerificationFoldPairs

/-! The HT3 selector agrees with the pair used in the verifier at each
of the 378 absorbing rounds. The upper tier never needs a future node. -/

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen (layer)
set_option autoImplicit false
set_option maxRecDepth 7000

def pick (i : Fin 9) (k : Nat) := (layer 3).schedule i (41 - k)

def firstIndex (i : Fin 9) (k : Nat) := VerifyChains.Fold.left (layer 3) (pick i k)

def choice (i : Fin 9) (k : Nat) := choose (BitVec.ofNat 64 (13+i.val)) (BitVec.ofNat 64 k)

set_option maxHeartbeats 3000000 in
private theorem checked : ∀ i : Fin 9, ∀ k : Fin 42,
    (choice i k.val).pos = BitVec.ofNat 64 (firstIndex i k.val) ∧
    (choice i k.val).steps ≤ 25 ∧ (choice i k.val).cycles ≤ 28 := by
  decide +kernel

theorem selected (i : Fin 9) {k : Nat} (hk : k < 42) :
    (choice i k).pos = BitVec.ofNat 64 (firstIndex i k) ∧
    (choice i k).steps ≤ 25 ∧ (choice i k).cycles ≤ 28 :=
  checked i ⟨k,hk⟩

theorem earlier (i : Fin 9) (k : Nat) :
    firstIndex i k < 13+i.val ∧
    (firstIndex i k ≠ 12 → firstIndex i k + 1 < 13+i.val) ∧
    (firstIndex i k = 12 ↔ pick i k = 6) := by
  have prior := VerifyChains.Fold.prior (3 : Fin 4) i (41-k)
  have h := prior.earlier
  have first : firstIndex i k < 13 + 2*Uniform2753.CountScreen.Row.delay i := prior.first
  have eq : firstIndex i k = 12 ↔ pick i k = 6 := by
    unfold firstIndex VerifyChains.Fold.left
    change (if pick i k < 7 then 2*pick i k else 13+2*(pick i k - 7)) = 12 ↔ _
    split <;> omega
  refine ⟨by omega, ?_, eq⟩
  intro no
  have second : firstIndex i k + 1 < 13 + 2*Uniform2753.CountScreen.Row.delay i :=
    prior.second (fun padded => no (eq.mpr (prior.pad.mp padded).2))
  omega

end Alias29.U2752.LeafMark.Fold
