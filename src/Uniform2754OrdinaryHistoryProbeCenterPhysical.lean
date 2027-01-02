import Uniform2754OrdinaryHistoryProbeCenterDraw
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
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

open Blend
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype J]
  (v : J → ℚ) (r : Ranks J) (S : Finset Probe)
  (c : N → PhysicalRanks.Column) (j : N → J)

def suffix (p : X → Path) (w : Path) (x : N → X) (y : List (Draw X J)) :=
  let R := {d : Draw X J // d ∈ y}
  terminal r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun d : R => completePath (p d.val.1) d.val.2.1))
    (Sum.elim c (fun d : R => d.val.2.1))
    (Sum.elim j (fun d : R => d.val.2.2)) w

theorem covered (need : ∀ q ∈ S,required q) (x : N → X) (y : List (Draw X J))
    (h : suffix r c j p w x y) :
    ∀ q ∈ left r S c j w (p ∘ x),∃ d ∈ y,q ∈ meets r S p w d := by
  intro q hq
  obtain ⟨u,g⟩ := mem_sdiff.mp hq
  obtain ⟨i|d,b⟩ := suppliesAll _ _ _ _ _ h q (need q u)
  · exact False.elim (g (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨u,b⟩⟩))
  exact ⟨d.val,d.property,mem_filter.mpr ⟨u,b⟩⟩

theorem price (need : ∀ q ∈ S,required q) (low : ∀ y,0 ≤ v y)
    (C : N → Row p w) (L : List (Blend I p w)) :
    (∑ x ∈ pool C,spin v L (fun y => if suffix r c j p w x y then 1 else 0)) ≤
      ∑ b,total C * Blend.realPrice v r S L (rest r S c j w b) := by
  refine le_trans ?_ (charge v r S c j low C L)
  apply sum_le_sum
  intro x _
  apply Blend.spinBound v r S low _ _ _ (fun _ => by split <;> norm_num)
  intro y hy
  apply covered r S c j need
  split at hy
  · assumption
  norm_num at hy
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

theorem physical (need : ∀ q ∈ S,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (upper : ℕ → ℚ)
    (cap : ∀ k, k ≤ A.length → diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i) k ≤ upper k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Signed.mix A upper 0 := by
  have h := Blend.pooledInvoice (T:=T × (N → Word)) j0 v S tot low
    (fun z => m z.1 * total (C z.1)) (fun z => mul_nonneg (pos z.1) (totalLow (C z.1)))
    (fun z => target z.1) (fun z => ranks z.1) (fun z => L z.1) (fun z => bound z.1)
    (fun z => special z.1)
    (fun z => rest (ranks z.1) S (c z.1) (j z.1) (target z.1) z.2)
    A (fun z => commonRates z.1) rates upper
    (fun k hk => by simp only [Fintype.sum_prod_type];exact cap k hk)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  apply sum_le_sum
  intro t _
  apply le_trans (mul_le_mul_of_nonneg_left
    (price v (ranks t) S (c t) (j t) need low (C t) (special t :: L t)) (pos t))
  simp only [mul_sum,mul_assoc,le_refl]
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
