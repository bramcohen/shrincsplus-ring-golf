import SignLogCapSeekEmitted2752
import SignLogCapSeekBounds2752
import TopSeekPartner

/-! The partner scan of the shared seek code, read in the seek invariant's terms. In
`scanning` the cursor x16 is slot r of the opposite child and the key x21 is the
supplier's tag. A run of n unequal labels (TopSeek.Skipped) leaves `emitted` unchanged
(the note's mismatch identity), and the label the code compares is the tag. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s : M} {n : Counts} {i t r : ℕ}

theorem slot_add (l : Tree) (i r j : ℕ) :
    slot l i r + BitVec.ofNat 64 (32*j) = slot l i (r+j) := by
  unfold slot w
  rw [← BitVec.ofNat_add]
  congr 1
  ring

/-- The label read by the scan is the slot's tag. -/
theorem label_slot (l : Tree) {i j : ℕ} (hi : i < 2^(height l+1)) (hj : j ≤ cap l i) :
    TopSeek.label s (slot l i j) = tag l s i j := by
  have al : (slot l i j).toNat % 8 = 0 := by
    rw [slot_toNat l hi hj]
    have := start_mod l i
    omega
  unfold TopSeek.label tag
  rw [TopSeek.word_eq_getWord32 al]
  rfl

theorem opp_lt (l : Tree) {i : ℕ} (top : i < 2^height l) (t : ℕ) :
    opp i t < 2^(height l+1) := by
  unfold opp
  rw [Nat.pow_succ]
  omega

theorem supplier_lt (l : Tree) {i : ℕ} (top : i < 2^height l) (t : ℕ) :
    2*i+t%2 < 2^(height l+1) := by
  rw [Nat.pow_succ]
  omega

/-- A key that differs from a scanned label means the oriented pair disagrees. -/
theorem miss_agrees (top : i < 2^height l) {a : ℕ} (ha : a ≤ cap l (opp i t))
    (key : s.getReg .x21 = tag l s (2*i+t%2) (t/2))
    (diff : s.getReg .x21 ≠ TopSeek.label s (slot l (opp i t) a)) :
    agrees l s i (orient t a) = false := by
  rw [label_slot l (opp_lt l top t) ha,key] at diff
  unfold agrees orient
  rcases Nat.mod_two_eq_zero_or_one t with e|e
  · have o : opp i t = 2*i+1 := by unfold opp; omega
    rw [if_pos e]
    rw [o,e,Nat.add_zero] at diff
    exact beq_eq_false_iff_ne.mpr diff
  · have o : opp i t = 2*i := by unfold opp; omega
    rw [if_neg (by omega)]
    rw [o,e] at diff
    exact beq_eq_false_iff_ne.mpr (Ne.symm diff)

/-- A key equal to a scanned label means the oriented pair agrees. -/
theorem hit_agrees (top : i < 2^height l) {a : ℕ} (ha : a ≤ cap l (opp i t))
    (key : s.getReg .x21 = tag l s (2*i+t%2) (t/2))
    (eq : s.getReg .x21 = TopSeek.label s (slot l (opp i t) a)) :
    agrees l s i (orient t a) = true := by
  rw [label_slot l (opp_lt l top t) ha,key] at eq
  unfold agrees orient
  rcases Nat.mod_two_eq_zero_or_one t with e|e
  · have o : opp i t = 2*i+1 := by unfold opp; omega
    rw [if_pos e]
    rw [o,e,Nat.add_zero] at eq
    exact beq_iff_eq.mpr eq
  · have o : opp i t = 2*i := by unfold opp; omega
    rw [if_neg (by omega)]
    rw [o,e] at eq
    exact beq_iff_eq.mpr eq.symm

/-- A run of m unequal labels from cursor r keeps `emitted`. -/
theorem skipped_emitted (top : i < 2^height l)
    (cur : s.getReg .x16 = slot l (opp i t) r)
    (key : s.getReg .x21 = tag l s (2*i+t%2) (t/2))
    {m : ℕ} (fit : r + m ≤ cap l (opp i t)) (no : TopSeek.Skipped s m) :
    emitted l s i t (r+m) = emitted l s i t r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have diff := (no m (by omega)).2
    rw [TopSeek.slot,cur,slot_add] at diff
    rw [← Nat.add_assoc,emitted_miss (miss_agrees top (by omega) key diff)]
    exact ih (by omega) (fun j hj => no j (by omega))

#print axioms label_slot
#print axioms miss_agrees
#print axioms hit_agrees
#print axioms skipped_emitted
end Alias29.U2752.LogHeads.Bucket.Site.S11
