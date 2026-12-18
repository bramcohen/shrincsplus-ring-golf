import Uniform2754ChainPrefixProofOpenFee
import Uniform2754ChainRepairGapClass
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount.Full
variable {j : ℕ} (v : LateCount.Full.Population k n j x)


def classCost (g : ℤ) (u : Pattern) := tileFee g u *
  Tilt.binomial (3*g.toNat+2) (fun r =>
    probability (history v.H) * 2 * (1/2:ℚ)^u.bits * orderedCost univ v.unit (u.degree+r))

theorem groupPrice (l : 32 ≤ j) (hi : j < 34) {y g : ℤ} (small : g ≤ 28)
    (u : Pattern) (d : ℕ) (A : Bucket n → Prop)
    (hit : ∀ b, A b → ∃ xs ys : Demand n,
        fixedGap v y g xs ys b ∧ xs.length=d ∧ Regular (xs++ys) ∧ code (xs++ys)=u) :
    probability A ≤ classCost v g u := by
  let T := univ.filter A
  have get (b : ↥T) : ∃ zs : Demand n,
      fixedGap v y g (zs.take d) (zs.drop d) b ∧ Regular zs ∧ code zs=u := by
    obtain ⟨xs,ys,h,len,reg,e⟩ := hit b (mem_filter.mp b.property).2
    exact ⟨xs++ys, by simpa [← len] using h, reg,e⟩
  choose f ok using get
  let S := univ.image f
  have good (zs) (hz : zs ∈ S) : Regular zs ∧ code zs=u := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact (ok b).2
  let B := fun zs : Demand n => fixedGap v y g (zs.take d) (zs.drop d)
  let C := fun zs => tileFee g u * bonus (3*g.toNat+2) zs (priorCost v zs)
  have union : probability A ≤ ∑ zs ∈ S, C zs := by
    apply bucketUnion A S B C
    · intro b h
      let a : ↥T := ⟨b,mem_filter.mpr ⟨mem_univ b,h⟩⟩
      exact ⟨f a,mem_image_of_mem _ (mem_univ a),(ok a).1⟩
    intro zs hz
    obtain ⟨reg,e⟩ := good zs hz
    have bound := fixedPrice v l hi (y:=y) small (xs:=zs.take d) (ys:=zs.drop d)
      (by simpa using reg)
    rw [List.take_append_drop,e] at bound
    exact bound
  unfold C at union
  rw [← mul_sum] at union
  apply union.trans
  exact mul_le_mul_of_nonneg_left
    (poolBonus S u (fun zs hz => (good zs hz).2) (priorCost v) v.unit
      (mul_nonneg (probNN (history v.H)) (by norm_num : (0:ℚ) ≤ 2))
      (unitFloor v) (fun _ _ => le_rfl) _) (tileNN _ _)
#print axioms groupPrice
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
