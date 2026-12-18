import SeamJoint
import SeamMix
import PulseRows
namespace Short2755.Primary.Trio.Track.Price
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open Both
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
attribute [local instance] records prefixes
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll token headPattern bucket
variable (i : Fin 31) (x : Phys)

theorem rollFine (hi : layer i = 0) (se : Trio.exceptional x)
    (v : Helpers i) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Helpers i) (fun B => if inside x v B then g (occupancy i B (dest i x)) else 0) ≤
      (∏ j, rolled x (v j) 42) *
        totalCost univ (fun j => bern (fineRate x (atSeam x se) (v j))) g := by
  simp_rw [realCount x i hi]
  rw [priced]
  apply (fineJoint _ x (atSeam x se) se v g nn inc).trans
  apply mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => massNN _) (fun _ _ => headPaid _ _))
  apply sum_nonneg
  intro u _
  apply mul_nonneg _ (nn _)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _ <;> simp only [bern] <;>
    unfold fineRate fee limit occupancyRate <;> split_ifs <;> norm_num

def prefixFee (se : Trio.exceptional x) (v : Helpers i) :=
  (∏ j, rolled x (v j) 42) *
    totalCost univ (fun j => bern (fineRate x (atSeam x se) (v j))) (Both.ceiling i x v)

def direct (se : Trio.exceptional x) := ∑ r : Prefix i x, prefixFee i x se (rep i x r)

theorem prefixBound (hi : layer i = 0) (se : Trio.exceptional x) :
    FullGuard.tracePrice i x ≤ direct i x se := by
  unfold FullGuard.tracePrice exactBill direct
  rw [←pushforward]
  apply le_trans _ (sum_le_sum (s:=univ) (fun r _ =>
    rollFine i x hi se (rep i x r) _ (Both.ceilingNN i x _) (Both.ceilingInc i x _)))
  rw [←umean_sum]
  apply umean_mono
  intro B
  simp only [member]
  rw [sum_eq_single (label i x B)]
  · rw [if_pos rfl]
    exact Both.onePrefix i x hi _ B ((member i x B _).mpr rfl)
  · intro r _ ne
    exact if_neg (Ne.symm ne)
  · simp

#print axioms prefixBound
end
end Short2755.Primary.Trio.Track.Price
