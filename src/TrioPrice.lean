import TrioExactPair
import TrioSiblingBudget
import TrioJointEvent
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Trio (scaledOut envelope)
open Trio.Joint
variable (i : Fin 31)
abbrev Score := Phys → Helpers i → Matrix (load i) → ℚ
def cap (f : Score i) (a b : ℕ) := ∀ x,
    umean (Helpers i) (fun D => umean (Matrix (load i)) (f x D)) ≤
      ActiveCert.size i / 2^48 * envelope (scaledOut a) (scaledOut b) x
theorem viaEvents {f : Score i} {a b : ℕ} {W : Type} [Fintype W]
    (ev : Phys → W → Fin (load i) → Event) (cost : Phys → W → ℚ)
    (nn : ∀ x w, 0 ≤ cost x w)
    (cover : ∀ x B, 0 < umean (Matrix (load i)) (f x B) →
      ∃ w, umean (Matrix (load i)) (f x B) ≤ cost x w ∧
      ∀ j, wire (B j) ∈ (ev x w j).paths)
    (total : ∀ x, (∑ w, cost x w * ∏ j, (ev x w j).price) ≤
      ActiveCert.size i / 2^48 * envelope (scaledOut a) (scaledOut b) x) : cap i f a b := by
  intro x
  let g (w : W) (B : Helpers i) := ∏ j, ind (ev x w j) (B j)
  have h (B : Helpers i) : umean (Matrix (load i)) (f x B) ≤ ∑ w, cost x w * g w B := by
    have pos (w : W) (_ : w ∈ univ) : 0 ≤ cost x w * g w B :=
      mul_nonneg (nn _ _) (prod_nonneg fun _ _ => indNN _ _)
    by_cases hp : 0 < umean (Matrix (load i)) (f x B)
    · obtain ⟨w,price,marks⟩ := cover x B hp
      apply le_trans _ (single_le_sum pos (mem_univ w))
      have e : g w B = 1 := prod_eq_one fun j _ => if_pos (marks j)
      rw [e,mul_one]
      exact price
    · exact (le_of_not_gt hp).trans (sum_nonneg pos)
  apply (umean_mono h).trans
  rw [umean_sum]
  apply le_trans _ (total x)
  apply sum_le_sum
  intro w _
  rw [umean_mul_left]
  apply mul_le_mul_of_nonneg_left _ (nn _ _)
  unfold g
  rw [Rank.product (fun j v => ind (ev x w j) v)]
  exact prod_le_prod (fun _ _ => umean_nonneg (indNN _)) (fun _ _ => Trio.Joint.single _)

theorem viaCap {f : Score i} {a b : ℕ} (hc : cap i f a b) :
    amount i (fun D R => ∑ x, f x D R) ≤ Cells.weight Windows.G i * ActiveCert.size i *
      (scaledOut a + 3/2048*scaledOut b) := by
  rw [amount,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  simp_rw [umean_sum]
  apply (sum_le_sum (fun x _ => hc x)).trans
  have h := Trio.envelopeMean (a:=scaledOut a) (b:=scaledOut b)
     (by unfold scaledOut; positivity) (by unfold scaledOut; positivity)
  rw [←mul_sum]
  rw [umean,Trio.card,Nat.cast_pow,Nat.cast_ofNat] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (ActiveCert.positive i))
  exact le_of_eq (by ring)

def fullScore (T : ℕ → ℚ → ℚ) (x : Phys) (B : Helpers i) (R : Matrix (load i)) :=
  exactCoin T i B R x
theorem baseline {a b : ℕ} (hn : load i ≤ 18) (hc : cap i (pairCost i) a b) :
    amount i (siblings i) ≤ Cells.weight Windows.G i * ActiveCert.size i *
      (scaledOut a + 3/2048*scaledOut b) := (directBudget i hn).trans (viaCap i hc)
theorem exactPrice (T : ℕ → ℚ → ℚ) {a b : ℕ} (hc : cap i (fullScore i T) a b) :
    amount i (fullSiblings T i) ≤ Cells.weight Windows.G i * ActiveCert.size i *
      (scaledOut a + 3/2048*scaledOut b) := by
  rw [exactAmount]
  exact viaCap i hc
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 5000
theorem threeBaseline (u : cap 6 (pairCost 6) 30892412 5823547437)
    (v : cap 7 (pairCost 7) 56232035 10255943599)
    (w : cap 8 (pairCost 8) 100414645 17712203383) :
    amount 6 (siblings 6) + amount 7 (siblings 7) + amount 8 (siblings 8) ≤ 26709502/10^12 := by
  apply (add_le_add (add_le_add ((baseline 6 (by decide) u).trans siblings16)
     ((baseline 7 (by decide) v).trans siblings17)) ((baseline 8 (by decide) w).trans siblings18)).trans
  norm_num
theorem threeFull (T : ℕ → ℚ → ℚ)
    (u : cap 6 (fullScore 6 T) 31122398 6047846323)
    (v : cap 7 (fullScore 7 T) 56690458 10687364659)
    (w : cap 8 (fullScore 8 T) 101305099 18520534825) :
    amount 6 (fullSiblings T 6) + amount 7 (fullSiblings T 7) + amount 8 (fullSiblings T 8) ≤ 27117961/10^12 := by
  apply (add_le_add (add_le_add (exactPrice 6 T u) (exactPrice 7 T v)) (exactPrice 8 T w)).trans
  decide +kernel
#print axioms viaEvents
#print axioms threeBaseline
#print axioms threeFull
end
end Short2755.Primary.TrioCross
