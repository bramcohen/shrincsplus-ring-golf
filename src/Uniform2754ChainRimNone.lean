import Uniform2754ChainRimLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}

theorem noPalette (h : Clear g r b) (off : ¬ (picks A Z).Nonempty)
    (y : Named D A.D Z.D r b) : 0 < Fintype.card (darkLabels g r b) := by
  by_contra miss
  have none (j : darkLabels g r b) : False := miss (Fintype.card_pos_iff.mpr ⟨j⟩)
  have first (i : A.D) : False := none (pool h (y.1 (.inr i)))
  have last (i : Z.D) : False := none (later h y i)
  let a : A.D → Wide.Ticket := fun i => (first i).elim
  let z : Z.D → Wide.Ticket := fun i => (last i).elim
  exact off ⟨(a,z),mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (first i).elim),
    Fintype.mem_piFinset.mpr (fun i => (last i).elim)⟩⟩

theorem mixZero {n : ℕ} (hn : 0 < n) (f : ℕ → ℚ) :
    mix (netList true (fun (_ : Fin n) (_ : Bool) => 0)) f 0 = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [netList,Signed.mix]

theorem noMenu (h : Clear g r b) (off : ¬ (picks A Z).Nonempty)
    (u : ℕ) (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ) :
    best d root score A Z u g r b = 0 := by
  unfold best
  refine sum_eq_zero fun y _ => ?_
  have eq (j : H) : unitFee d root score A Z y u g j = fun _ => 0 :=
    funext (empty _ _ _ _ _ _ _ _ off)
  simp only [numericFee,eq]
  exact mixZero (noPalette h off y) _

theorem lowerSlot {d : Fin 4} {m : Mask} {x : Row H 8}
    (ok : EligibleCharts (b:=b) d m x A Z) :
    ∀ i, ∀ t ∈ A.menu i,d.val ≤ t.d.val := by
  intro i t ht
  have mem := Assignment.atList _ (ok.1 i ht)
  have suf : t.d ∈ Witness.suffix m d := of_decide_eq_true (List.mem_filter.mp mem).2
  exact Nat.le_of_lt (Finset.mem_filter.mp suf).2

#print axioms noMenu
#print axioms lowerSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
