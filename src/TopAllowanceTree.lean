import TopAllowanceCheck
import TopAllowanceLayers

/-! The 412-tip HT3 tree sampled with independent lists. The 19-bit
root labels are uniform, and all other joins reduce fresh uniform
120-bit low fields. No assumption about successful searches is needed.
The relation of this experiment to the machine is a separate question. -/
namespace Uniform2752.Top.Allowance
open RootRead Trees TreeCost Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
set_option maxRecDepth 16000
noncomputable section

def tree : Shape := .join modulus size 1 westShape eastShape

def matchesHeap (j : ℕ) : Shape → Bool
  | .leaf n => decide (412 ≤ j ∧ j < 824 ∧ n = 5)
  | .join m c t p q =>
    decide (j < 412 ∧ m = (row j).modulus ∧ c = (row j).child ∧
      t = (row j).target) && matchesHeap (2*j) p && matchesHeap (2*j+1) q

def tips : Shape → ℕ
  | .leaf _ => 1
  | .join _ _ _ p q => tips p + tips q

theorem schedule : matchesHeap 1 tree = true ∧ tree.valid = true ∧ tips tree = 412 := by
  decide +kernel

def experiment : Sample tree :=
  pair modulus size 1 (fun h : RootRead.Lists => h) (sample westShape) (sample eastShape)

def reads (a : experiment.Ω) := calls tree 1 (experiment.tape a)

/-- Remove exactly one first entry per leaf. Each internal node pays
for its entries at its parent, as in TreeCost.calls. -/
def later : (p : Shape) → ℕ → Tape p → ℕ
  | .leaf _, t, _ => t - 1
  | .join _ n _ p q, t, x =>
    let s := Pair.used (n+n) t x.1
    t + later p ((s+1)/2) x.2.1 + later q (s/2) x.2.2

private theorem prepaid {p : Shape} {j t : ℕ} (hp : matchesHeap j p = true)
    (hc : 0 < j) (ht : 0 < t) (x : Tape p) :
    t + calls p t x = tips p + later p t x := by
  induction p generalizing j t with
  | leaf => simp only [calls, tips, later]; omega
  | join m n c p q l r =>
    simp only [matchesHeap, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hn : 0 < n := by
      rw [hp.1.1.2.2.1]
      unfold row
      split_ifs <;> decide
    let s := Pair.used (n+n) t x.1
    have hs : 1 < s := (Pair.lt_used x.1).mpr ⟨by omega, by simp [Pair.cntP, ht]⟩
    have hl := l hp.1.2 (by omega) (show 0 < (s+1)/2 by omega) x.2.1
    have hr := r hp.2 (by omega) (show 0 < s/2 by omega) x.2.2
    simp only [calls, tips, later]
    dsimp [s] at hl hr hs
    omega

theorem reads_eq (a : experiment.Ω) :
    reads a = 412 + (later tree 1 (experiment.tape a) - 1) := by
  have e := prepaid schedule.1 (by decide) (by decide : 0 < 1) (experiment.tape a)
  rw [schedule.2.2] at e
  have pos (p : Shape) (h : matchesHeap 1 p = true) (x : Tape p) : 1 ≤ later p 1 x := by
    cases p with
    | leaf => simp [matchesHeap] at h
    | join => simp only [later]; omega
  have h := pos _ schedule.1 (experiment.tape a)
  unfold reads
  omega

theorem tree_price :
    let _ := experiment.finite
    (𝔼 a : experiment.Ω, z ^ reads a) ≤
    𝔼 p : RootRead.Lists, z ^ used p *
      (value (sheet west) ((used p+1)/2) * value (sheet east) (used p/2)) :=
  pair_le west_paid east_paid modulus size 1 (fun h : RootRead.Lists => h) 1

/-- The full fresh tree meets the numerator in the 14,107 test after
paying the first draw of each tip in the fixed part. -/
theorem search_price :
    let _ := experiment.finite
    (𝔼 a : experiment.Ω, z ^ (reads a - 412)) ≤ (numerator:ℝ)/scale := by
  let _ := experiment.finite
  have hz := lt_of_lt_of_le zero_lt_one RootRead.one_le
  apply (mul_le_mul_iff_of_pos_left (pow_pos hz 412)).mp
  rw [mul_expect]
  refine le_trans ?_ (tree_price.trans (root_price root_checked))
  refine ex_le_ex fun a => ?_
  have le : 412 ≤ reads a := (reads_eq a).symm ▸ Nat.le_add_right _ _
  rw [← pow_add, Nat.add_sub_of_le le]

#print axioms search_price
#print axioms schedule
#print axioms reads_eq
#print axioms tree_price

end
end Uniform2752.Top.Allowance
