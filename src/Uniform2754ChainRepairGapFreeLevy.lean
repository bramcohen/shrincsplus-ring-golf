import Uniform2754ChainRepairGapFreeSet
import Uniform2754ChainRepairGapFreeScalar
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


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

theorem freeLevy (lo : 29 ≤ n) (hi : n ≤ 73) {R h : ℕ} (pos : 0 < R) (len : 0 < h)
    (last : j+12+d.w.depth+h-1 ≤ 40) (space : (R:ℤ)*size h ≤ 1024)
    (q : loose 10 d.Q) (g : ∀ i,loose 10 (d.A i))
    {v : ℕ → ℕ} (cert : Projected n 40 v)
    {p : ℚ} (nn : 0 ≤ p) (cap : FreeBook.invoice n (j+12+d.w.depth+h-1)
      (Coins.Integers.census v) ≤ p) :
    d.residualPrice R ≤ d.prior * (∏ a,d.uplift a) *
      ((d.gapStarts R).card * levy n R (j+12+d.w.depth) h * p) := by
  let T := j+12+d.w.depth
  let D := subsequent n R T h
  have tm := d.w.time
  have early := d.early
  unfold residualPrice
  rw [mul_assoc ((d.gapStarts R).card:ℚ),mul_left_comm,
    ←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun a _ => ?_
  let f := align d.frame d.w.depth a
  have fold (x : Ticket) : probability (d.residualRun R a x) ≤
      ∑ S∈D,probability (d.laterSet f R S x) := by
    refine bucketUnion _ D (fun S => d.laterSet f R S x) _ ?_ fun S _ => le_rfl
    rintro z ⟨⟨Q,hb,fr,pc,sh⟩,free⟩
    obtain ⟨S,m,l⟩ := nextCover lo hi (by omega) (d.gapRoot ⟨Q,hb,fr,pc,sh⟩)
      d.w.inside tm d.w.space free pos (by omega) space
    exact ⟨S,m,⟨Q,fr⟩,earlier hb fr sh,l,pc.1.1.1.1.1⟩
  refine (avgMono fold).trans ?_
  rw [averageSum,levy,sum_mul,mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [←mul_assoc]
  refine d.laterSetBound f (mem_powerset.mp (mem_filter.mp hs).1) len last lo hi q g
    (FreeBook.projected cert) nn ?_
  rw [FreeBook.full (by omega)]
  exact cap
#print axioms freeLevy
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

