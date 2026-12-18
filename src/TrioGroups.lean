import TrioCross
import TrioPath
namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open RootSize (interaction)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
variable {J K : Type} [Fintype J] [DecidableEq K]
def row (key : J → K) (p : J) := univ.filter fun q => key p = key q
def outside (key : J → K) (g : J → ℚ) :=
  ∑ p, ∑ q, if key p = key q then 0 else g p * g q

theorem within (key : J → K) (g : J → ℚ) {N : ℕ} (h : ∀ p, (row key p).card ≤ N) :
    (∑ p, g p)^2 ≤ (∑ p, (N:ℚ) * (g p)^2) + outside key g := by
  let a (p q : J) := if key p = key q then g p ^ 2 else 0
  let b (p q : J) := if key p = key q then 0 else g p*g q
  have h₁ (p : J) : ∑ q, a p q ≤ (N:ℚ) * (g p)^2 := by
    unfold a
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h p)) (sq_nonneg _)
  have h₂ : ∑ p, ∑ q, g p*g q ≤
      ∑ p, ∑ q, ((a p q + a q p)/2 + b p q) := by
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro q _
    by_cases e : key p = key q
    · simp only [a,b,e,if_true,add_zero]
      nlinarith only [sq_nonneg (g p - g q)]
    · simp [a,b,e,Ne.symm e]
  rw [pow_two,sum_mul]
  simp only [mul_sum]
  simp only [sum_add_distrib,←sum_div] at h₂
  rw [sum_comm (f:=fun p q => a q p)] at h₂
  apply h₂.trans
  rw [show (∑ p, ∑ q, a p q) + (∑ p, ∑ q, a p q) = 2*(∑ p, ∑ q, a p q) by ring,
    mul_div_cancel_left₀ _ (show (2:ℚ) ≠ 0 by norm_num)]
  exact add_le_add (sum_le_sum fun p _ => h₁ p) le_rfl

theorem grouped (key : J → K) {N : ℕ} (h : ∀ p, (row key p).card ≤ N)
    (x : ℚ) (f g : J → ℚ) (retained : ∑ j, f j ≤ x) (shrink : ∀ j, g j ≤ f j) :
    price x ≤ (∑ j, (f j - g j + (N:ℚ) * (g j)^2/(4*d .equal))) +
      outside key g / (4*d .equal) + (x - ∑ j, f j) := by
  have hd := (repricing .equal).1
  apply (optimal ((sum_le_sum (fun j _ => shrink j)).trans retained)).trans
  rw [sum_add_distrib,sum_sub_distrib,←sum_div]
  have v := div_le_div_of_nonneg_right (within key g h) (show 0 ≤ 4*d .equal by positivity)
  rw [add_div] at v
  linarith only [v]

def frontKey (N : ℕ) (p : Trio.Phys) :=
   (p.1, Fin.init (α:=fun r : Fin 14 => Terminal.L r.castSucc) p.2,
    (p.2 (Fin.last 13)).val/N)

theorem short (N : ℕ) (hn : 0 < N) (p : Trio.Phys) :
    (row (frontKey N) p).card ≤ N := by
  let last (q : Trio.Phys) := (q.2 (Fin.last 13)).val
  let index (q : Trio.Phys) : Fin N := ⟨last q % N, Nat.mod_lt _ hn⟩
  apply le_trans _ (Fintype.card_fin N).le
  apply Finset.card_le_card_of_injOn index (fun _ _ => mem_univ _)
  intro a ha b hb h
  have eq := ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  unfold frontKey at eq
  simp only [Prod.mk.injEq] at eq
  apply Prod.ext eq.1
  rw [←Fin.snoc_init_self a.2,←Fin.snoc_init_self b.2,eq.2.1]
  have hv : a.2 (Fin.last 13) = b.2 (Fin.last 13) := by
    apply Fin.ext
    have he : last a % N = last b % N := congrArg Fin.val h
    have hd : last a / N = last b / N := eq.2.2
    change last a = last b
    rw [←Nat.mod_add_div (last a) N,←Nat.mod_add_div (last b) N,he,hd]
  rw [hv]
#print axioms grouped
#print axioms short
end
end Short2755.Primary.TrioCross
