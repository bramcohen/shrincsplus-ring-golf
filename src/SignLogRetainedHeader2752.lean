import SignLogRetainedMatched2752

/-! See SignLogRetainedHeader2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}
open Attached (lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
variable {p : Place} {pairs : Lower.Pairs}
open LowerFrames (choose w position origin level)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (wireIndex foldHeader shiftStep)
open Verifier.PathBudget (treeKind shallow)
open PathWire (profile)

def maxDepth (l : Layer) : ℕ := choose l 8 9 8

theorem blockStart (l : Layer) : ∀ d : Fin 10, d.val ≤ maxDepth l →
    position l (2^d.val) = (w (2^d.val),w (maxDepth l - d.val)) := by
  cases l <;> decide +kernel

theorem blockPosition (l : Layer) {d j : ℕ} (hd : d ≤ maxDepth l)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    position l j = (w (2^d), w (maxDepth l-d)) := by
  have cap : maxDepth l ≤ 9 := by cases l <;> decide
  have small : 2^d ≤ 2^9 := Nat.pow_le_pow_right (by decide) (hd.trans cap)
  induction j, lo using Nat.le_induction with
  | base => exact blockStart l ⟨d,by omega⟩ hd
  | succ n _ ih =>
    have prev := ih (by omega)
    have ne : w (n+1) ≠ w (2^d) <<< (1:ℕ) := by
      intro eq
      have same := congrArg BitVec.toNat eq
      simp only [w,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq] at same
      rw [pow_succ] at hi
      omega
    rw [position,prev,if_neg ne]

theorem maxDepth_eq (p : Place) (l : Layer) :
    maxDepth l = depth p l + shallow (profile p) (wireIndex l) := by
  have h : depth p l = PathWire.count (profile p) (lower l) := by
    cases l with
    | ht0 => exact PathWire.lower_count p .ht0
    | ht1 => exact PathWire.lower_count p .ht1
    | ht2 => exact PathWire.lower_count p .ht2
  rw [h]
  exact (show ∀ k : Fin 4, maxDepth l = PathWire.count k (lower l) + shallow k (wireIndex l)
    by cases l <;> decide +kernel) _

theorem routeFrame (p : Place) (l : Layer) (j : ℕ) (positive : 1 ≤ j) (hj : j ≤ depth p l + 1) :
    let R := Lower.route (lower l) (row p l)
    let W := walk l (row p l) j
    w W - origin l W = w (R / 2^j) ∧ level l W = w (maxDepth l - (depth p l + 1 - j)) := by
  let R := Lower.route (lower l) (row p l)
  let d := depth p l + 1 - j
  let W := walk l (row p l) j
  have sum : d + j = depth p l + 1 := Nat.sub_add_cancel hj
  have hr : R < 2^(depth p l+1) := route_lt l (routeBound p l)
  have small : R / 2^j < 2^d := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,sum]
    exact hr
  have eq : W = R / 2^j + 2^d := by
    change (2^(depth p l+1) + R) / 2^j = _
    rw [← sum,pow_add,Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity)]
  have cap : maxDepth l ≤ 9 := by cases l <;> decide
  have le : d ≤ maxDepth l := by
    have := maxDepth_eq p l
    unfold d
    omega
  have pos := blockPosition l le (j := W) (by omega) (by rw [pow_succ]; omega)
  change w W - (position l W).1 = w (R / 2^j) ∧ (position l W).2 = w (maxDepth l-d)
  rw [pos]
  refine ⟨?_,rfl⟩
  have bound : 2^d ≤ 2^9 := Nat.pow_le_pow_right (by decide) (le.trans cap)
  apply BitVec.eq_of_toNat_eq
  change (w W - w (2^d)).toNat = _
  simp only [w,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem stepDirection (v : Word) (m : ℕ) :
    (v >>> (1:ℕ)) >>> m = v >>> (m+1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    pow_succ,Nat.mul_comm (2^1)]

theorem shiftRoute (l : Layer) (p : Place) (j : ℕ) :
    w (Lower.route (lower l) (row p l)) >>> j = w (Lower.route (lower l) (row p l) / 2^j) := by
  have hr : Lower.route (lower l) (row p l) < 2^64 := by
    rcases depth_route l (routeBound p l) with ⟨_,d,_⟩|⟨_,d,_⟩ <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,w,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) hr)]

theorem walkHeader (l : Layer) (p : Place) (m : ℕ) (hm : m+2 ≤ depth p l) :
    hdr l (walk l (row p l) (m+2)) =
      foldHeader (treeKind (wireIndex l))
        ((w (Lower.route (lower l) (row p l)) >>> (1:ℕ)) >>> m)
        (w (shallow (profile p) (wireIndex l)+1) + w m) := by
  have int := (walk_internal l (routeBound p l) (by omega : 1 ≤ m+2) hm).2
  obtain ⟨base,lev⟩ := routeFrame p l (m+2) (by omega) (by omega)
  have kind : choose l (0x200 : Word) 0x1200 0x2200 = treeKind (wireIndex l) := by
    cases l <;> rfl
  have height : w (maxDepth l - (depth p l + 1 - (m+2))) =
      w (shallow (profile p) (wireIndex l)+1) + w m := by
    have sum : maxDepth l - (depth p l + 1 - (m+2)) =
        shallow (profile p) (wireIndex l)+1 + m := by rw [maxDepth_eq]; omega
    rw [sum]
    exact BitVec.ofNat_add ..
  rw [hdr,LowerFrames.header,if_pos int,base,lev,kind,height,foldHeader,stepDirection,
    shiftStep,shiftRoute]
  rw [BitVec.or_comm _ (treeKind _),BitVec.or_assoc]

#print axioms maxDepth

#print axioms blockStart
#print axioms blockPosition
#print axioms maxDepth_eq
#print axioms routeFrame
#print axioms stepDirection
#print axioms shiftRoute
#print axioms walkHeader
end Alias29.U2752.LogHeap.Logical.Traverse
end
