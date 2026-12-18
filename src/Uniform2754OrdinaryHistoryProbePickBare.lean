import Uniform2754OrdinaryHistoryProbePickMarketRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (C : ∀ t,N → Center.Row p (target d t))
    (M : ℚ) (mass : ∀ t,(∏ i,(C t i).M)=M)
include a tot mass


include j0

theorem bareCenters (low : ∀ j,0 ≤ v j) (size : Fintype.card N ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1), if Center.suffix (routed r z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x [] then (1:ℚ) else 0) ≤
      M * RimArithmetic.transfer (Fintype.card N) 0 := by
  by_cases h : M=0
  · have empty (t : SampleIndex) : Center.pool (C t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have pos : (0:ℚ) < ((Center.pool (C t)).filter fun y =>
          Center.words p y = Center.words p x).card :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      have impossible := pos.trans_le (Center.fiber (C t) (Center.words p x))
      simp only [Center.total,prod_div_distrib,mass,h,zero_div,lt_self_iff_false] at impossible
    simp only [h,empty,sum_empty,mul_zero,sum_const_zero,zero_mul,le_refl]
  let u : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  have pos : 0 < M := by
    apply lt_of_le_of_ne _ (Ne.symm h)
    rw [←mass u]
    exact prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C u i).cap)
  let m : SampleIndex → ℚ := fun _ => scale 0 / M
  have full (t : SampleIndex) : m t * Center.total (C t) = scale (Fintype.card N) := by
    rw [Center.total,prod_div_distrib,mass,prod_const,card_univ]
    unfold m scale
    field_simp
  have cheap := centersAlone j0 a tot m C full low
    (fun _ => div_nonneg (by unfold scale; positivity) pos.le) size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap pos.le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [←mul_assoc,←mul_assoc,show M * m z.1=scale 0 from mul_div_cancel₀ _ h]


#print axioms bareCenters
end Seam.Pool

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Signed
def wholeList : {k : ℕ} → (Fin k → BidRow I p w q) → List (ℚ × ℚ)
  | 0,_ => []
  | _+1,a => whole a

theorem everyFlat (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (wholeList a) (rateTable (Fintype.card N)) 0 := by
  cases n with
  | succ n => exact flat v tot low left right C a size
  | zero =>
    rw [wholeList,Signed.mix,rateTable]
    split
    · simpa [pulse0] using raw v tot low C a
    unfold positiveParts
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _)
      ((Nat.cast_nonneg _).trans (centersPaid C)))
    have h := bareCenters q (futureAligned w q v tot left right) tot (futureCenters w q C)
      (∏ i,(C i).M) (fun _ => rfl) low (by simpa only [Nat.add_zero] using size)
    refine le_trans ?_ h
    unfold direct
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
    apply sum_congr rfl
    intro x _
    rw [noAxes,sum_singleton]
    have hzero := exactSuffix (routed (futureRouting q) z.1) (fun u => (z.2 u).1)
      (fun u => (z.2 u).2) p (Pool.target (futureTargets w q) z.1) x
      (fun k : Fin 0 => read ((Fin.elim0 k : Atom I X)))
    simp at hzero
    have z0 : (∏ k,fee v (a k) (Fin.elim0 k))=1 := by simp
    rw [z0,one_mul]
    exact if_congr hzero.symm rfl rfl

#print axioms everyFlat
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
