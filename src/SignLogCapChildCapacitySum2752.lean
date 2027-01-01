import SignLogCapChildChargeLimit2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Local time and reserve". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Finset
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)

def depthCost (leaves i a u : Nat) :=
  800*a + (if i < leaves then 4*(u*u) else 2000*a) +
    (if 4 ≤ i then 7*(a*(a-1)/2) else 0)

def costRows (leaves : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | a::as,i => i * depthCost leaves i a (as.headD 0) + costRows leaves as (2*i)

theorem depthCost_eq {leaves a : Nat} {as : List Nat}
    (row : i = 2 ∨ 4 ≤ i) (range : i = leaves ∨ 2*i ≤ leaves)
    (hj : j ∈ Ico i (2*i)) :
    capacityCost leaves (rowCap (a::as) i) j = depthCost leaves i a (as.headD 0) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have child (q : Nat) (low : 2*i ≤ q) (high : q < 2*(2*i)) :
      rowCap (a::as) i q = as.headD 0 := by
    rw [rowCap,if_neg (by omega)]
    cases as with
    | nil => rfl
    | cons => rw [rowCap,if_pos high]; rfl
  rw [capacityCost,depthCost,child (2*j) (by omega) (by omega),
    child (2*j+1) (by omega) (by omega),rowCap,if_pos hi]
  simp only [show (j < leaves) = (i < leaves) from propext (by omega),
    show (4 ≤ j) = (4 ≤ i) from propext (by omega)]

theorem sumCapacity {leaves : Nat} (cs : List Nat) (i : Nat)
    (row : i = 2 ∨ 4 ≤ i) (size : i*2^cs.length = 2*leaves) :
    ∑ j ∈ Ico i (2*leaves), capacityCost leaves (rowCap cs i) j = costRows leaves cs i := by
  induction cs generalizing i with
  | nil =>
    simp only [List.length_nil,pow_zero,Nat.mul_one] at size
    rw [size,Ico_self,sum_empty,costRows]
  | cons a as ih =>
    rw [List.length_cons,pow_succ,← Nat.mul_assoc] at size
    have next : 2*i*2^as.length = 2*leaves := by
      rw [Nat.mul_assoc,Nat.mul_comm 2 (i * _)]
      exact size
    have range : i = leaves ∨ 2*i ≤ leaves := by
      cases as with
      | nil => simp only [List.length_nil,pow_zero,Nat.mul_one] at size; omega
      | cons b bs =>
        rw [List.length_cons,pow_succ,← Nat.mul_assoc] at size
        have h := Nat.le_mul_of_pos_right i (by positivity : 0 < 2^bs.length)
        omega
    have rest (j : Nat) (hj : j ∈ Ico (2*i) (2*leaves)) :
        capacityCost leaves (rowCap (a::as) i) j = capacityCost leaves (rowCap as (2*i)) j := by
      have lo := (mem_Ico.mp hj).1
      simp only [capacityCost,rowCap,if_neg (by omega : ¬j < 2*i),
        if_neg (by omega : ¬2*j < 2*i),if_neg (by omega : ¬2*j+1 < 2*i)]
    rw [← sum_Ico_consecutive _ (by omega : i ≤ 2*i) (by omega : 2*i ≤ 2*leaves),
      sum_congr rfl rest,ih _ (.inr (by omega)) next,costRows]
    congr 1
    rw [sum_congr rfl (fun j hj => depthCost_eq (a := a) (as := as) row range hj),
      sum_const,Nat.card_Ico,smul_eq_mul,show 2*i-i = i by omega]

theorem capacityBudget (h : Height) :
    (∑ j ∈ Ico 2 (2*h.count), capacityCost h.count (childLayout h).cap j) +
      12332*24500 = (initial h.value.toNat).phi := by
  have eq (j : Nat) (hj : j ∈ Ico 2 (2*h.count)) :
      capacityCost h.count (childLayout h).cap j =
        capacityCost h.count (rowCap ((caps h).drop 1) 2) j := by
    have lo := (mem_Ico.mp hj).1
    change capacityCost h.count (rowCap (0 :: (caps h).drop 1) 1) j = _
    simp only [capacityCost,rowCap,if_neg (by omega : ¬j < 2*1),
      if_neg (by omega : ¬2*j < 2*1),if_neg (by omega : ¬2*j+1 < 2*1)]
  rw [sum_congr rfl eq,sumCapacity _ _ (.inl rfl) (by cases h <;> rfl)]
  cases h <;> decide

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
