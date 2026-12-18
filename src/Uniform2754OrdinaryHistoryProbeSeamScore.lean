import Uniform2754OrdinaryHistoryProbeSeamLaw
import Uniform2754OrdinaryHistoryDrawScore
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

variable {X I : Type} {U : Finset X} {A : Finset I}
theorem lawUnion {p : X → Path} {w : Path} (L : I → Finset X) (W : I → Bool → ℚ)
    (cover : ∀ a ∈ U,∃ i ∈ A,a ∈ L i) (each : ∀ i ∈ A,Law p w (L i) (W i)) :
    Law p w U (fun y => ∑ i ∈ A,W i y) := by
  refine ⟨unionInput L W cover (fun i hi => (each i hi).base),
    countCover L _ cover (fun i hi => (each i hi).mass),?_⟩
  intro n hn y hy T sub _ pin V small dir
  letI : DecidableEq X := Classical.typeDecidableEq X
  have pos : (0:ℚ) < 2^(44-(36+n)) := by positivity
  rw [←le_div_iff₀ pos,sum_div]
  refine countCover (fun i => V ∩ L i) _ ?_ ?_
  · intro a ha
    obtain ⟨i,hi,h⟩ := cover a (sub (small ha))
    exact ⟨i,hi,mem_inter.mpr ⟨ha,h⟩⟩
  intro i hi
  rw [le_div_iff₀ pos]
  rcases (V ∩ L i).eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact (each i hi).base.low _
  have g : V ∩ L i ⊆ V := inter_subset_left
  exact (each i hi).point n hn y hy (V ∩ L i) inter_subset_right ne
    (fun a ha => pin a (small (g ha))) _ (Subset.refl _)
    (fun a ha b hb => dir a (g ha) b (g hb))

variable {p : X → Path} {w : Path} {Z L : Finset X}
  {u j n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem lawScore (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,scoreHit (p a) w d far n)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Law p w L (fun y => N * scoreRate u v d far n o y) := by
  let sets := fun j => L.filter fun a =>
    ∃ x ∈ allowed far j n,x < size j ∧ markAt (p a) w (28+d.val) j x
  let W := fun j y => N * chain (28+d.val) j (allowed far j n)
    (startCost u 7 (28+d.val) j v) o y
  simp only [scoreRate,mul_sum]
  refine lawUnion (A:=depths far n) sets W ?_ ?_
  · intro a ha
    obtain ⟨j,hj,h⟩ := acrossDepth (group a ha)
    exact ⟨j,hj,mem_filter.mpr ⟨ha,h⟩⟩
  intro j hj
  have small := (mem_Icc.mp (mem_filter.mp hj).1).2
  exact lawReach (d:=d) (D:=allowed far j n) hu hw old ((filter_subset _ _).trans sub)
    small (fun a ha => (mem_filter.mp ha).2) o (fun t ht a ha => hit t ht a (mem_filter.mp ha).1)


#print axioms lawScore
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
