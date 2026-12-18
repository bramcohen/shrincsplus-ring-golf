import TrioWindowRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
def H (u j : ℕ) : ℚ := pairCount u j
def sigma : ℚ := 15/2048
def rho : ℚ := 8*mu+sigma

theorem Hrange (u j : ℕ) : 0 ≤ H u j ∧ H u j ≤ 2 := by
  unfold H
  constructor
  · positivity
  have hs : seam u ≤ 1 := by unfold seam; split <;> decide
  exact_mod_cast (singleCount u j).trans (Nat.add_le_add_left hs 1)

theorem expandH (u j : ℕ) : H u j = ∑ k ∈ range 32, if landing u k=j then 1 else 0 := by
  simp [H,pairCount,keys,sum_boole]

theorem Hdst (u o : ℕ) : umean Suf (fun x => H u (atEnd o x)) ≤ mu := by
  simp_rw [expandH,umean_sum]
  apply (sum_le_sum fun k _ => dstRate o (landing u k)).trans
  norm_num [sum_const,card_range,mu]

theorem Hsrc (o j : ℕ) : umean Suf (fun x => H (at40 o x) j) ≤ mu := by
  simp_rw [expandH,umean_sum]
  apply (sum_le_sum fun k _ => srcRate o j k).trans
  rcases (show j%2=0 ∨ j%2=1 by omega) with h|h <;> rw [h] <;> decide +kernel
variable {I : Type} [DecidableEq I] (D : Finset I) (u a : I → ℕ)
def single (v j : ℕ) : ℚ := (seam v:ℚ) + ∑ i ∈ D, (H (u i) j + H v (a i))
theorem singleRange (hD : D.card=4) (v j : ℕ) : 0 ≤ single D u a v j ∧ single D u a v j ≤ 17 := by
  unfold single
  constructor
  · exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => add_nonneg (Hrange _ _).1 (Hrange _ _).1)
  have hs : seam v ≤ 1 := by unfold seam; split <;> decide
  have h := add_le_add (Nat.cast_le.mpr hs : (seam v:ℚ) ≤ (1:ℕ))
    (sum_le_sum (s:=D) fun i _ => add_le_add (Hrange (u i) j).2 (Hrange v (a i)).2)
  exact h.trans (by norm_num [hD])
theorem singleRate (hD : D.card=4) (o : ℕ) :
    umean Suf (fun x => single D u a (at40 o x) (atEnd o x)) ≤ rho := by
  unfold single
  simp only [umean_add,umean_sum]
  apply (add_le_add (seamRate o)
    (sum_le_sum (s:=D) fun i _ => add_le_add (Hdst (u i) o) (Hsrc o (a i)))).trans
  norm_num [hD,rho,mu,sigma]
#print axioms singleRate
end Window
end
end Short2755.Primary.TrioCross
