import TraceLabel
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge taps echo lowPos pos Rank.endpoint trace profile event wire
attribute [local instance] records
variable (i : Fin 31) (x : Phys) (last : ℕ → Curve)
def bill := ∑ w : Witness i x, price i x last w * ∏ j, (occurs i x w j).price

theorem average (hi : layer i = 0) :
    umean (Fin (load i) → Path) (value i x last) ≤ bill i x last := by
  let f (w : Witness i x) (B : Fin (load i) → Path) := ∏ j, ind (occurs i x w j) (B j)
  have nn (w : Witness i x) : 0 ≤ price i x last w := le_max_left _ _
  have h (B : Fin (load i) → Path) : value i x last B ≤
      ∑ w, price i x last w * f w B := by
    have pos (w : Witness i x) (_ : w ∈ univ) : 0 ≤ price i x last w * f w B :=
      mul_nonneg (nn _) (prod_nonneg fun _ _ => indNN _ _)
    apply le_trans _ (single_le_sum pos (mem_univ (describe i x B)))
    have e : f (describe i x B) B = 1 := prod_eq_one fun j _ => if_pos (covered i x B j)
    rw [e,mul_one,realized i x last hi B]
    exact le_max_right _ _
  apply (umean_mono h).trans
  rw [umean_sum]
  unfold bill
  apply sum_le_sum
  intro w _
  rw [umean_mul_left]
  apply mul_le_mul_of_nonneg_left _ (nn _)
  unfold f
  rw [Rank.product (fun j v => ind (occurs i x w j) v)]
  exact prod_le_prod (fun _ _ => umean_nonneg (indNN _)) (fun _ _ => Joint.single _)

theorem direct (hi : layer i = 0) :
    umean (Fin (load i) → Path) (fun B => dp i B x) ≤
      bill i x (fun n j => best (Cert.exactMean n) (rho^j*(base i*RootSize.second n))) :=
  average i x (fun n j => best (Cert.exactMean n) (rho^j*(base i*RootSize.second n))) hi

#print axioms positiveCover
#print axioms average
#print axioms direct
end
end Short2755.Primary.Trio.Track
