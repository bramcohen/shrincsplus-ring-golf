import Uniform2754ChainRepairGapRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type} [DecidableEq J] (F : Roster n k j i J)
open AnyCut.Grouped

def cost (T : Finset Layout) (c o x : ℚ) (V : ℕ → ℚ) :=
  ∑ s∈T,markers (geom F s) o * Grouped.upper (geom F s) c o x V

theorem sweep (d : Tariff F) (T : Finset Layout) (sub : ∀ z,key F z∈T)
    {c o x A : ℚ} (hc : 1 ≤ c) (ho : 0 ≤ o) (ha : 0 ≤ A) (hx : 0 ≤ x)
    (roll : ∀ b,RawGroups.rollup F.H (scaled F d) (mass F) b ≤ A*o^b)
    (Z : Scale) (b : ℕ) (nz : 0<x^b) :
    inputs univ (entry F) c Z b ≤ A * cost F T c o x (Grouped.read Z b) / x^b := by
  have nn : ∀ s∈T,0 ≤ A*markers (geom F s) o := by
    intro s _
    exact mul_nonneg ha (prod_nonneg fun z _ => add_nonneg (GapEdges.aliasNN z)
      (mul_nonneg ho (le_trans (by norm_num) (GapEdges.edgePos z))))
  refine (collect univ (entry F) (key F) T (fun z _ => sub z) hc Z b (geom F)
    (fun s => A*markers (geom F s) o) (fun s _ => matchKey F s) ho nn hx nz
    (fun s _ => (source F d s).pieces (matchKey F s) ha ho roll)).trans (le_of_eq ?_)
  simp only [cost,mul_sum,mul_assoc]
#print axioms sweep
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

