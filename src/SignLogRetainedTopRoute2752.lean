import SignLogRetainedTopPairs2752
import SignLogRetainedTrees2752

/-! See SignLogRetainedTopRoute2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

theorem topCounts (K : Fin 4) :
    width K 4 = topCount K ∧ repeats K 4 = topCount K ∧ topCount K ≤ 7 ∧
    shallow K 3 = K.val/2 := by
  fin_cases K <;> decide +kernel

theorem topLength (p : Place) :
    topCount (profile p) + 1 = HT3.top p.2.2.2.val := by
  unfold topCount profile Stores.profileNumber HT3.top
  split_ifs <;> rfl

def topLow (K : Fin 4) := if K.val < 2 then 512 else 412
def topHigh (K : Fin 4) := if K.val < 2 then 823 else 511

theorem topInterval (p : Place) :
    topLow (profile p) ≤ HT3.leaf p.2.2.2.val ∧
    HT3.leaf p.2.2.2.val ≤ topHigh (profile p) := by
  have := p.2.2.2.isLt
  unfold topLow topHigh profile Stores.profileNumber HT3.leaf
  split_ifs <;> omega

theorem topParentOffset (p : Place) (lt : m < topCount (profile p)) :
    HT3.node p.2.2.2.val (m+2) - 2^(topCount (profile p)-m) =
      HT3.key p.2.2.2.val / 2^(m+2) := by
  have sum : HT3.leaf p.2.2.2.val = 2^(topCount (profile p)+2) + HT3.key p.2.2.2.val := by
    rw [show topCount (profile p)+2 = HT3.top p.2.2.2.val+1 by have := topLength p; omega]
    unfold HT3.leaf HT3.top HT3.key
    split <;> omega
  rw [HT3.node,sum,show topCount (profile p)+2 =
    (topCount (profile p)-m)+(m+2) by omega,pow_add,Nat.add_comm (_ * _) _,
    Nat.add_mul_div_right _ _ (by positivity)]
  omega

theorem Retained.topLeaf (r : Retained x d w z s i) :
    leafWord r.a 3 = BitVec.ofNat 64 x.p.2.2.2.val := by
  change BitVec.ofNat 64 (layout r.a).1.1.2.2.2.val = _
  rw [r.place]

theorem Retained.topKey (r : Retained x d w z s i) :
    leafIndex 3 (leafWord r.a 3) = HT3.word (HT3.key x.p.2.2.2.val) := by
  have := x.p.2.2.2.isLt
  rw [r.topLeaf,leafIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    show cutoff 3 = 312 by decide +kernel,HT3.key]
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [HT3.word,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      show (BitVec.ofNat 64 312 >>> (1:ℕ)).toNat = 156 by rfl]
    omega

theorem KeptHead.topTreeZero (head : KeptHead r) : Verifier.DrawEntry.tree r.a 3 = 0 := by
  have packed : Verifier.DrawEntry.tree r.a 3 = d.getMem 4320 >>> (37:Nat) := by
    unfold Verifier.DrawEntry.tree Verifier.RingDigits.positions
    rw [head.stages.two.req.coords.packed,r.place]
    rfl
  have := x.p.1.isLt
  have := x.p.2.1.isLt
  have := x.p.2.2.1.isLt
  have := x.p.2.2.2.isLt
  apply BitVec.eq_of_toNat_eq
  rw [packed,BitVec.toNat_ushiftRight,packed_pos head.stages.two.req.coords,Nat.shiftRight_eq_div_pow]
  change Keys.pos x.p / 2^37 = 0
  unfold Keys.pos
  omega

#print axioms topCounts
#print axioms topLength
#print axioms topInterval
#print axioms topParentOffset
#print axioms Retained.topLeaf
#print axioms Retained.topKey
#print axioms KeptHead.topTreeZero
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
