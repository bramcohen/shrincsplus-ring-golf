import SignLogCapWalkAccount2752
import SignLogCapWalkPhi2752

/-! The usage totals of the ghost account, their capacity bounds, and how
a production or a partner scan changes them. See
docs/reduction/Carbon3OwnerWalkLive.md, section 2.1.

Rows `2 ≤ r < count` are internal, rows `count ≤ r < 2*count` are tips.
Twin probes are counted on rows `4 ≤ r`; the root children 2 and 3 are
indexed instead. The capacity totals come from `prior`, the prefix sum
of the row capacities.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Stores.OwnerOffer (count)
open LogHeads.Bucket.Site.ChildInsert (slotsF tipsL testsQ probesT)
open Finset
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def usage (h : Height) (a : Account) (s : MachineState) : Sums :=
  ⟨∑ r ∈ Ico 2 h.count, a.c r, ∑ r ∈ Ico h.count (2*h.count), a.c r,
    ∑ r ∈ Ico 2 h.count, a.swept r, ∑ r ∈ Ico 4 (2*h.count), twins (a.c r),
    a.c 2 + a.c 3, (count s).toNat, pad s⟩

variable {h : Height} {a : Account} {s t : MachineState} {r v : Nat}

theorem twins_mono {n m : Nat} (le : n ≤ m) : twins n ≤ twins m :=
  Nat.div_le_div_right (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1))

/-- A sum over rows of the capacity is a difference of prefix sums. -/
theorem cap_sum (h : Height) {i k : Nat} (lo : 2 ≤ i) (le : i ≤ k) :
    ∑ r ∈ Ico i k, (childLayout h).cap r =
      (childLayout h).prior k - (childLayout h).prior i := by
  induction k, le using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, ih, (childLayout h).step k (by omega)]
    have := (childLayout h).step
    have mono : (childLayout h).prior i ≤ (childLayout h).prior k := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => rw [(childLayout h).step k (by omega)]; omega
    omega

theorem internal_total (h : Height) :
    ∑ r ∈ Ico 2 h.count, (childLayout h).cap r = slotsF h.value.toNat - tipsL h.value.toNat := by
  rw [cap_sum h le_rfl (by cases h <;> decide)]
  cases h <;> rfl

theorem tip_total (h : Height) :
    ∑ r ∈ Ico h.count (2*h.count), (childLayout h).cap r = tipsL h.value.toNat := by
  rw [cap_sum h (by cases h <;> decide) (by omega)]
  cases h <;> rfl

theorem tests_total (h : Height) :
    ∑ r ∈ Ico 2 h.count, (childLayout h).cap (2*r) * (childLayout h).cap (2*r) =
      testsQ h.value.toNat := by
  cases h <;> decide

theorem probes_total (h : Height) :
    ∑ r ∈ Ico 4 (2*h.count), twins ((childLayout h).cap r) ≤ probesT h.value.toNat := by
  cases h <;> decide

theorem root_caps (h : Height) :
    (childLayout h).cap 2 = 12250 ∧ (childLayout h).cap 3 = 12250 := by
  cases h <;> exact ⟨rfl, rfl⟩


theorem sum_bump (S : Finset Nat) (a : Account) (r : Nat) :
    ∑ x ∈ S, (a.bump r).c x = ∑ x ∈ S, a.c x + if r ∈ S then 1 else 0 := by
  have : ∀ x ∈ S, (a.bump r).c x = a.c x + if r = x then 1 else 0 := by
    intro x _
    simp only [Account.bump]
    by_cases e : r = x
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm e), if_neg e, Nat.add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]

theorem sum_twins_bump (S : Finset Nat) (a : Account) (r : Nat) :
    ∑ x ∈ S, twins ((a.bump r).c x) = ∑ x ∈ S, twins (a.c x) + if r ∈ S then a.c r else 0 := by
  have : ∀ x ∈ S, twins ((a.bump r).c x) = twins (a.c x) + if r = x then a.c r else 0 := by
    intro x _
    simp only [Account.bump]
    split_ifs with e1 e2 e2
    · subst e1; exact twins_step _
    · exact absurd e1.symm e2
    · exact absurd e2.symm e1
    · simp
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]

theorem sum_scan (S : Finset Nat) (a : Account) (r v : Nat) :
    ∑ x ∈ S, (a.scan r v).swept x = ∑ x ∈ S, a.swept x + if r ∈ S then v else 0 := by
  have : ∀ x ∈ S, (a.scan r v).swept x = a.swept x + if r = x then v else 0 := by
    intro x _
    simp only [Account.scan]
    by_cases e : r = x
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm e), if_neg e, Nat.add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq]

/-- An internal production at row `r`. -/
theorem usage_bump_internal (lo : 2 ≤ r) (hi : r < h.count) :
    (usage h (a.bump r) t).int = (usage h a s).int + 1 ∧
    (usage h (a.bump r) t).tip = (usage h a s).tip ∧
    (usage h (a.bump r) t).q = (usage h a s).q ∧
    (usage h (a.bump r) t).tw = (usage h a s).tw + (if 4 ≤ r then a.c r else 0) ∧
    (usage h (a.bump r) t).idx = (usage h a s).idx + (if r < 4 then 1 else 0) := by
  simp only [usage]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [sum_bump, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]
  · rw [sum_bump, if_neg (fun m => by have := mem_Ico.mp m; omega), Nat.add_zero]
  · rw [sum_twins_bump]
    by_cases f : 4 ≤ r
    · rw [if_pos (mem_Ico.mpr ⟨f, by omega⟩), if_pos f]
    · rw [if_neg (fun m => by have := mem_Ico.mp m; omega), if_neg f]
  · simp only [Account.bump]
    by_cases f : r < 4
    · rw [if_pos f]
      rcases (by omega : r = 2 ∨ r = 3) with e | e <;> subst e <;> simp <;> omega
    · rw [if_neg f, if_neg (by omega), if_neg (by omega)]
      rfl

/-- A tip production at row `r`. -/
theorem usage_bump_tip (lo : h.count ≤ r) (hi : r < 2*h.count) :
    (usage h (a.bump r) t).int = (usage h a s).int ∧
    (usage h (a.bump r) t).tip = (usage h a s).tip + 1 ∧
    (usage h (a.bump r) t).q = (usage h a s).q ∧
    (usage h (a.bump r) t).tw = (usage h a s).tw + a.c r ∧
    (usage h (a.bump r) t).idx = (usage h a s).idx := by
  have big : 16 ≤ h.count := by cases h <;> decide
  simp only [usage]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [sum_bump, if_neg (fun m => by have := mem_Ico.mp m; omega), Nat.add_zero]
  · rw [sum_bump, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]
  · rw [sum_twins_bump, if_pos (mem_Ico.mpr ⟨by omega, hi⟩)]
  · simp only [Account.bump]
    rw [if_neg (by omega), if_neg (by omega)]

/-- A partner scan of `v` tests at the internal row `r`. -/
theorem usage_scan (lo : 2 ≤ r) (hi : r < h.count) (v : Nat) :
    (usage h (a.scan r v) t).int = (usage h a s).int ∧
    (usage h (a.scan r v) t).tip = (usage h a s).tip ∧
    (usage h (a.scan r v) t).q = (usage h a s).q + v ∧
    (usage h (a.scan r v) t).tw = (usage h a s).tw ∧
    (usage h (a.scan r v) t).idx = (usage h a s).idx := by
  simp only [usage]
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  rw [sum_scan, if_pos (mem_Ico.mpr ⟨lo, hi⟩)]

/-- The usage totals fit the capacity totals. -/
theorem usage_bounds (valid : Account.Valid h a) :
    (usage h a s).int ≤ slotsF h.value.toNat - tipsL h.value.toNat ∧
    (usage h a s).tip ≤ tipsL h.value.toNat ∧
    (usage h a s).q ≤ testsQ h.value.toNat ∧
    (usage h a s).tw ≤ probesT h.value.toNat ∧
    (usage h a s).idx ≤ 24500 := by
  have two : 2 < h.count := by cases h <;> decide
  simp only [usage]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← internal_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr; exact valid.cap r this.1 (by omega)
  · rw [← tip_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr
      have big : 16 ≤ h.count := by cases h <;> decide
      exact valid.cap r (by omega) this.2
  · rw [← tests_total h]
    exact sum_le_sum fun r hr => by
      have := mem_Ico.mp hr; exact valid.swept r this.1 this.2
  · refine le_trans (sum_le_sum fun r hr => ?_) (probes_total h)
    have := mem_Ico.mp hr
    exact twins_mono (valid.cap r (by omega) this.2)
  · have := valid.cap 2 le_rfl (by omega)
    have := valid.cap 3 (by decide) (by omega)
    have := root_caps h
    omega

#print axioms twins_mono
#print axioms cap_sum
#print axioms internal_total
#print axioms tip_total
#print axioms tests_total
#print axioms probes_total
#print axioms sum_bump
#print axioms sum_twins_bump
#print axioms sum_scan
#print axioms usage_bump_internal
#print axioms usage_bump_tip
#print axioms usage_scan
#print axioms usage_bounds
end Alias29.U2752.LogCap.OwnerWalk
