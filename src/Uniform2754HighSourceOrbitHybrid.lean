import Uniform2754HighSourceOrbitFlat
import Uniform2754HighSourceOrbitMask
import Uniform2754HighSourceOrbitAxes
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance eqProbeOrbitHybrid : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem rollCut (K : ℕ) (short : ∀ t,(S t).card≤37) (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t)))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (size : Fintype.card N + A.length ≤ 78)
    (lim : Uniform2754.HighSource.Rolling.ceiling radius A)
    (mass : K≤Fintype.card N → ∑ t,m t*(∏ i,(C t i).M) ≤ 1)
    (cap : Fintype.card N < K → ∀ h, h ≤ A.length →
      Uniform2754.HighSource.Rolling.atRate radius (fun i => ∑ t,∑ b,m t * total (C t) *
        moment j0 v (recorded (target t) (ranks t) (S t))
          (rest (ranks t) (S t) (c t) (j t) (target t) b) i) h ≤
      Uniform2754.HighSource.Rolling.limit sparseReceipt (Fintype.card N) h) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Uniform2754.HighSource.Rolling.ordered (cappedSeed K) (Fintype.card N) (A.map unspent) := by

  by_cases lo : Fintype.card N < K
  · rw [lowSeed lo]
    exact rollSparse j0 v S short need tot low m pos target ranks c j C L special A commonRates
      size lim (cap lo)
  have big : K≤Fintype.card N := le_of_not_gt lo
  have gn : 0 ≤ massProduct (A.map unspent) := by
    unfold massProduct
    apply List.prod_nonneg
    intro a ha
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mr
    have h := lim q mq
    simp only [radius,unspent] at *
    linarith only [h.1,h.2]
  exact rollFlat v K big tot low m pos target C (fun t => special t :: L t) A commonRates
    (mass big) gn
    (fun t x y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)
    (by intros;split <;> norm_num)
#print axioms rollCut
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2900000

def hybridGrid (K : ℕ) (L : List Rolling.Step) (H c : ℕ) :=
  Joint.packed (Rolling.project (Rolling.run L (Rolling.cappedSeed K)) H c)

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)

theorem runCapGood (K : ℕ) (L : List Rolling.Step) :
    Rolling.good (Rolling.run L (Rolling.cappedSeed K)) := by
  induction L with
  | nil =>
    intro p
    simp only [Rolling.run,Rolling.cappedSeed,Rolling.seed]
    split
    · split
      · exact Rolling.pricesGood _ _
      split <;> norm_num
    exact le_rfl
  | cons S L ih =>
    intro z
    exact sum_nonneg fun p h => mul_nonneg (ih p) (Rolling.entryNN S h z)

theorem hybridValid (K : ℕ) (L : List Rolling.Step) (H c : ℕ) :
    Joint.valid (hybridGrid K L H c) := by
  intro h d i j
  unfold hybridGrid
  rw [Rolling.projection]
  exact sum_nonneg fun z _ => mul_nonneg (runCapGood K L _) (by unfold Joint.factor;positivity)

theorem hybridScore {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i hn hi y (R y)) (K : ℕ)
    (U : J → Joint.Query) (L : J → List Rolling.Step) (H c : J → ℕ)
    (sameU : ∀ y j,(R y j).u=U j)
    (sameG : ∀ y j,(R y j).grid=hybridGrid K (L j) (H j) (c j))
    (ok : ∀ j,(U j).grant.ok)
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => (R y j).p f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * ∑ j,score (U j) (p j) (hybridGrid K (L j) (H j) (c j)) := by
  refine (rowsSelected k i hn hi R hh lo early
    (fun y => producerCover k i hn hi y (R y) (P y))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [avgSeries]
  apply sum_le_sum
  intro j _
  simp_rw [sameU,sameG]
  rw [meanScore]
  apply scoreMono (U j) (ok j) _ (hybridValid K (L j) (H j) (c j)) (ceil j) (fun _ _ _ _ _ => le_rfl)
  intro f
  rw [←avgConst (A:=Ticket) 0]
  exact avgMono (fun y => (R y j).nn f)
#print axioms hybridScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
