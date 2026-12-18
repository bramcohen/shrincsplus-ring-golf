import Uniform2754OrdinaryHistoryProbePickBandsDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem plainSum (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (l : H → Paired.Role)
    (empty : ∀ j,l j=none) (F : (H → Choice) → ℚ) :
    (∑ i : Paired.Choices g u b f l,F (Paired.picked i)) =
      ∑ r ∈ Wide.available u b g,F (Choice.plain ∘ r) := by
  let o (x : H) := Paired.offers (g x) u b f (l x)
  have e (x : H) : o x = (Paired.menu (g x) u b).map Choice.plain := by
    simp only [o,empty x,Paired.offers]
  have nd (x : H) : (o x).Nodup := by
    rw [e]
    exact (uniqueMenu ..).map (fun _ _ p => Choice.plain.inj p)
  have p (x : H) (a : Fin (o x).length) :
      ∃ r ∈ Paired.menu (g x) u b,Choice.plain r = (o x).get a := by
    apply List.mem_map.mp
    exact (show (o x).get a ∈ (o x) from List.get_mem ..) |> fun h => Eq.mp (congrArg (fun l => (o x).get a ∈ l) (e x)) h
  choose r hr h using p
  refine sum_bij (fun i _ x => r x (i x)) ?_ ?_ ?_ ?_
  · intro i _
    exact Fintype.mem_piFinset.mpr fun x => List.mem_toFinset.mpr (hr x (i x))
  · intro i _ j _ eq
    funext x
    apply (nd x).get_inj_iff.mp
    rw [←h,←h,show r x (i x)=r x (j x) from congrFun eq x]
  · intro z hz
    have pick (x : H) : ∃ i : Fin (o x).length,(o x).get i = Choice.plain (z x) := by
      apply List.mem_iff_get.mp
      rw [e]
      exact List.mem_map.mpr ⟨z x,List.mem_toFinset.mp (Fintype.mem_piFinset.mp hz x),rfl⟩
    choose i hi using pick
    exact ⟨i,mem_univ _,funext fun x => Choice.plain.inj ((h x (i x)).trans (hi x))⟩
  intro i _
  exact congrArg F (funext fun x => (h x (i x)).symm)

#print axioms plainSum
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
