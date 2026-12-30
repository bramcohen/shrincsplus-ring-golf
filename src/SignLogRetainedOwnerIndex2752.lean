import SignLogRetainedOwnerTip2752

/-! See SignLogRetainedOwnerPath2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open PathWire (profile owner observed)
open OwnerPath (top chosen sibling)
open Attached.Route (height)
open Verifier.PathBudget (width repeats start)
open Verifier.Descriptors (profileIndex)
variable {K : Fin 4} {m R : ℕ} {x : Paid} {L : Finset (Cache.Slot h)}

def routeHeight (K : Fin 4) : Height :=
  if K.val = 0 then .four else if K.val = 3 then .six else .five

theorem routeHeight_eq (p : Place) : routeHeight (profile p) = height p := by
  unfold routeHeight profile Stores.profileNumber height
  by_cases a : p.2.1.val < 960 <;> by_cases b : p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem routeFacts : ∀ K : Fin 4, OwnerPath.top (PathWire.owner K) ≤ 5 ∧
    (routeHeight K).count = 2^(OwnerPath.top (PathWire.owner K)+1) ∧
    width K 0 = OwnerPath.top (PathWire.owner K)+1 ∧ repeats K 0 = OwnerPath.top (PathWire.owner K) ∧
    (Verifier.PathBudget.start K 0).val = 0 := by decide +kernel

def ownerIndex (K : Fin 4) (R m : ℕ) := 2^(OwnerPath.top (PathWire.owner K)+1-m) + R / 2^m

def paidRow (x : Paid) (m : ℕ) := ownerIndex (profile x.p) x.rowIndex m

theorem ownerOffset (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1)) (le : m ≤ OwnerPath.top (PathWire.owner K)+1) :
    R / 2^m < 2^(OwnerPath.top (PathWire.owner K)+1-m) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel le]
  exact lt

theorem ownerRange (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1)) (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    2 ≤ ownerIndex K R m ∧ ownerIndex K R m < 2*(routeHeight K).count ∧
      (0 < m → ownerIndex K R m < (routeHeight K).count) := by
  have min : 2^1 ≤ 2^(OwnerPath.top (PathWire.owner K)+1-m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have max : 2^(OwnerPath.top (PathWire.owner K)+1-m) ≤ 2^(OwnerPath.top (PathWire.owner K)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have offset := ownerOffset lt (show m ≤ OwnerPath.top (PathWire.owner K)+1 by omega)
  rw [ownerIndex,(routeFacts K).2.1]
  have upper := Nat.add_lt_add_left offset (2^(OwnerPath.top (PathWire.owner K)+1-m))
  rw [← Nat.two_mul] at upper
  refine ⟨Nat.le_trans min (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le upper (Nat.mul_le_mul_left 2 max),?_⟩
  intro pos
  have small : 2^(OwnerPath.top (PathWire.owner K)+1-m+1) ≤ 2^(OwnerPath.top (PathWire.owner K)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ,Nat.mul_comm _ 2] at small
  exact Nat.lt_of_lt_of_le upper small

theorem ownerStep (K : Fin 4) (R : ℕ) (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    ownerIndex K R m = 2*ownerIndex K R (m+1) + R / 2^m % 2 := by
  have div : R / 2^(m+1) = R / 2^m / 2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  unfold ownerIndex
  rw [div,show OwnerPath.top (PathWire.owner K)+1-m = OwnerPath.top (PathWire.owner K)+1-(m+1)+1 by omega,
    Nat.pow_succ,Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,Nat.mul_comm _ 2]

theorem ownerBit (lt : R < 2^(OwnerPath.top (PathWire.owner K)+1)) (le : m ≤ OwnerPath.top (PathWire.owner K)) :
    OwnerPath.bit R m = 0 ↔ R / 2^m % 2 = 0 := by
  have := (routeFacts K).1
  have small : R < 2^64 := lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [OwnerPath.bit,mask_zero _ _ (by omega),BitVec.toNat_ushiftRight,HT3.word,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow]

theorem paidRange (x : Paid) (le : m ≤ OwnerPath.top (PathWire.owner (profile x.p))) :
    2 ≤ paidRow x m ∧ paidRow x m < 2*(height x.p).count ∧
      (0 < m → paidRow x m < (height x.p).count) := by
  rw [← routeHeight_eq]
  exact ownerRange (PathWire.owner_bound x.a _) le

theorem paidTop (x : Paid) :
    paidRow x (OwnerPath.top (PathWire.owner (profile x.p))+1) = 1 := by
  have lt := PathWire.owner_bound x.a (profile x.p)
  unfold OwnerPath.height at lt
  rw [paidRow,ownerIndex,Paid.rowIndex,Nat.sub_self,Nat.div_eq_of_lt lt] <;> rfl

theorem paidTip (x : Paid) : paidRow x 0 = (height x.p).count+x.rowIndex := by
  rw [paidRow,ownerIndex,countTop,Nat.sub_zero,pow_zero,Nat.div_one]

#print axioms routeHeight_eq
#print axioms routeFacts
#print axioms ownerOffset
#print axioms ownerRange
#print axioms ownerStep
#print axioms ownerBit
#print axioms paidRange
#print axioms paidTop
#print axioms paidTip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
