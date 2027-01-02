import SignHeadExact
import SignOwnerSources

/-! Ten fixed fields obtain their bounds from decoded memory and
the selected leaf records, independently of the winning answer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open HT3 (low high value)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {old d s entry : MachineState} {p : Place} {pr : Prior p d s}
  {a : BitVec 256} {n b : Nat} {q : Hash}

open OwnerFinish (capacity)

/-- The HT1 and HT2 labels retain one fewer bit than HT0 and HT3. -/
def width (i : Fin 4) := [120,119,119,120].getD i.val 0

structure Inputs (pr : Prior p d s) : Prop where
  pads : Blank d
  top : other p d < 2^62 * 190214365
  nonce : ∀ i, (nonces pr i).toNat < Wire.leafNonceR i
  first : ∀ i, labels pr i < 131 * 2^width i

theorem div_bound (i : Fin 4) {x : Nat} (h : x < 131 * 2^width i) :
    x / divisor i < 2^Wire.leafW i * Wire.leafH i := by
  have ok : ∀ j : Fin 4, 0 < divisor j ∧
      131 * 2^width j ≤ 2^Wire.leafW j * Wire.leafH j * divisor j := by
    apply four <;> decide
  exact (Nat.div_lt_iff_lt_mul (ok i).1).mpr (h.trans_le (ok i).2)

private theorem radii : ∀ k : Fin 4,
    capacity k 0 = 2^92 ∧ (∀ i : Fin 4, capacity k (134+i.val) = Wire.leafNonceR i) ∧
    capacity k 139 = 2^62 * 190214365 ∧
    ∀ i : Fin 4, capacity k (140+i.val) = 2^Wire.leafW i * Wire.leafH i := by
  decide +kernel

/-- Exactly the salt, leaf nonces, opposite quotient and carries.
The remaining nonce at 138 comes from the owner opening. -/
theorem fits (w : HeadTrail pr) (input : Inputs pr)
    (hit : AttachedEntry entry q old d n b a p) (k : Fin 4)
    (i : Nat) (whereAt : i = 0 ∨ 134 ≤ i) (hi : i < 144) (fixed : i ≠ 138) :
    (PackValue.triple s.mem i).toNat < capacity k i := by
  obtain ⟨salt,non,top,leaf⟩ := radii k
  rcases whereAt with rfl|lo
  · rw [w.salt_value input.pads hit, salt]
    exact ZMod.val_lt _
  by_cases early : i < 138
  · let j : Fin 4 := ⟨i-134,by omega⟩
    rw [show i = 134+j.val by dsimp only [j]; omega, w.nonce_value input.pads, non]
    exact input.nonce _
  by_cases boundary : i = 139
  · subst i
    rw [w.other_value input.pads,top]
    exact input.top
  let j : Fin 4 := ⟨i-140,by omega⟩
  rw [show i = 140+j.val by dsimp only [j]; omega, w.carry_value input.pads, leaf]
  exact div_bound _ (input.first _)

end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
