import Uniform2754OrdinaryHistoryProbePickPaths
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


theorem swapSuffix (e : Equiv.Perm (Fin n)) (r : Ranks Vector11)
    (c : N → PhysicalRanks.Column) (j : N → Vector11) (p : X → Path) (w : Path)
    (x : N → X) (y : Fin n → Blend.Draw X Vector11) :
    labeled r c j p w x (y ∘ e) ↔ labeled r c j p w x y := by
  let f : N ⊕ Fin n → N ⊕ Fin n := Sum.map id e
  have onto : Function.Surjective f := by
    rintro (i|i)
    · exact ⟨.inl i,rfl⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    exact ⟨.inr k,rfl⟩
  have lift {A : Type} (a : N → A) (b : Fin n → A) :
      (Sum.elim a b) ∘ f = Sum.elim a (b ∘ e) := by
    funext i
    cases i <;> rfl
  have h := relabel onto r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun i => completePath (p (y i).1) (y i).2.1))
    (Sum.elim c (fun i => (y i).2.1))
    (Sum.elim j (fun i => (y i).2.2)) w
  rw [lift,lift,lift] at h
  exact h

theorem swapCost (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (T : Fin n → Finset X) (e : Equiv.Perm (Fin n)) :
    sliceCost v C q (T ∘ e) = sliceCost v C q T := by
  unfold sliceCost
  apply sum_congr rfl
  intro z _
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  symm
  refine sum_bij (fun y _ => y ∘ e) ?_ ?_ ?_ ?_
  · intro y hy
    exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hy (e i))
  · intro y _ t _ h
    exact funext (fun i => by obtain ⟨k,rfl⟩ := e.surjective i; exact congrFun h k)
  · intro y hy
    refine ⟨y ∘ e.symm,Fintype.mem_piFinset.mpr ?_,by simp [Function.comp_def]⟩
    intro i
    simpa only [Function.comp_apply,e.apply_symm_apply] using Fintype.mem_piFinset.mp hy (e.symm i)
  intro y _
  apply congrArg₂ (· * ·)
  · exact (Equiv.prod_comp e (fun k => v (y k).2 / 1020)).symm
  exact if_congr (swapSuffix e (routed (futureRouting q) z.1)
    (fun u => (z.2 u).1) (fun u => (z.2 u).2)
    p (Pool.target (futureTargets w q) z.1) x
    (fun k => ((y k).1.1,(y k).1.2,(y k).2))).symm rfl rfl

#print axioms swapCost
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
