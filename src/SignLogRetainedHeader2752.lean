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

-- RetainedLowerPositions2752.md
private theorem doubleOrigin (d : Nat) :
    w (2^d) <<< (1 : Nat) = w (2^(d+1)) := by
  rw [Nat.pow_succ,BitVec.shiftLeft_eq_mul_twoPow,w,w,BitVec.ofNat_mul]
  rfl

private theorem blockTail (l : Layer) {d j : Nat} (hd : d ≤ maxDepth l)
    (start : position l (2^d) = (w (2^d),w (maxDepth l-d)))
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    position l j = (w (2^d),w (maxDepth l-d)) := by
  have cap : maxDepth l ≤ 9 := by cases l <;> decide
  have small : 2^(d+1) < 2^64 := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_trans hd cap))) (by decide)
  induction lo with
  | refl => exact start
  | @step m bound prev =>
    have prior := prev (Nat.lt_of_succ_lt hi)
    have ne : w (m+1) ≠ w (2^(d+1)) := by
      intro eq
      have same := congrArg BitVec.toNat eq
      simp only [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (Nat.lt_trans hi small)] at same
      exact (Nat.ne_of_lt hi) same
    rw [position,prior]
    simp only [doubleOrigin,if_neg ne]

theorem blockPosition (l : Layer) {d j : Nat} (hd : d ≤ maxDepth l)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    position l j = (w (2^d), w (maxDepth l-d)) := by
  apply blockTail l hd _ lo hi
  clear lo hi j
  induction d with
  | zero => cases l <;> rfl
  | succ d ih =>
    have pos := Nat.two_pow_pos (d+1)
    have span : 2^d < 2^(d+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have old := Nat.le_of_succ_le hd
    have prior := blockTail l old (ih old) (j := 2^(d+1)-1)
      (Nat.le_sub_one_of_lt span) (Nat.sub_lt pos (by decide))
    have next : 2^(d+1)-1+1 = 2^(d+1) := Nat.sub_add_cancel pos
    have down : w (maxDepth l-d) + (-1#64) = w (maxDepth l-(d+1)) := by
      have sub : maxDepth l-(d+1)+1 = maxDepth l-d := by
        rw [← Nat.sub_sub,Nat.sub_add_cancel (Nat.sub_pos_of_lt hd)]
      rw [← sub,
        w,BitVec.ofNat_add,BitVec.add_neg_eq_sub]
      exact BitVec.add_sub_cancel _ _
    conv => lhs; rw [← next,position,prior]
    simp only [next,doubleOrigin,if_true,down]

theorem blockStart (l : Layer) : ∀ d : Fin 10, d.val ≤ maxDepth l →
    position l (2^d.val) = (w (2^d.val),w (maxDepth l - d.val)) := by
  intro d hd
  apply blockPosition l hd (Nat.le_refl _)
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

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
  have le : d ≤ maxDepth l := by
    rw [maxDepth_eq p l]
    exact Nat.le_trans (Nat.sub_le_iff_le_add.mpr
      (Nat.add_le_add_left positive (depth p l))) (Nat.le_add_right _ _)
  have pos := blockPosition l le (j := W)
    (by rw [eq]; exact Nat.le_add_left _ _)
    (by rw [eq,Nat.pow_succ,Nat.mul_two]; exact Nat.add_lt_add_right small _)
  change w W - (position l W).1 = w (R / 2^j) ∧ (position l W).2 = w (maxDepth l-d)
  rw [pos]
  refine ⟨?_,rfl⟩
  change w W - w (2^d) = w (R / 2^j)
  rw [eq,w,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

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

#print axioms doubleOrigin
#print axioms blockTail
#print axioms blockStart
#print axioms blockPosition
#print axioms maxDepth_eq
#print axioms routeFrame
#print axioms stepDirection
#print axioms shiftRoute
#print axioms walkHeader
end Alias29.U2752.LogHeap.Logical.Traverse
end
