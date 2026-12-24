import Uniform2754LightLimitedTotal

/-! UNTESTED. Each ticket needs only a bound on its aggregate amount.
The choice of weight certificate is local to the ticket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def AmountBound (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T W : FitMenu.WeightTable) : Prop :=
  FitMenu.tableAmount (Event.width i) b (t.val+1) (A.menus i (6-b)) T
      (A.ordinary i (b-1)) (A.wild i (b-1)) ≤
    FitMenu.pairedAmount (Event.width i) b (t.val+1) T W (A.ordinary i (b-1)) (A.wild i (b-1))

theorem sum_map_le_rows {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem total_le_amounts (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals)
    (ok : ∀ i, F.LimitedInvoice t tags slots extra hits T i)
    (prices : ∀ i b, 1 ≤ b → b ≤ 6 →
      AmountBound (F.markedInputs t tags slots extra b) t b i (T i b) (W i b)) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have row (b : ℕ) (i : Fin 3) :
      F.tiledSharedUnits t tags slots extra hits (fillTail t T) b i ≤
        F.markedUnits t tags slots extra hits T W b i := by
    unfold tiledSharedUnits markedUnits
    by_cases h : 1 ≤ b ∧ b ≤ 6
    · rw [if_pos h, if_pos h]
      let A := F.markedInputs t tags slots extra b
      change tiledUnit A t b i (fillTail t T i b) ≤ pairedUnit A t b i (T i b) (W i b)
      unfold tiledUnit pairedUnit
      apply FitMenu.unit_mono
      refine ⟨?_, rfl⟩
      by_cases small : b ≤ 2
      · simpa only [fillTail, if_pos small, FitMenu.tableAmount_fill, AmountBound, A]
          using prices i b h.1 h.2
      · simpa only [fillTail, if_neg small, AmountBound, A] using prices i b h.1 h.2
    · simp only [if_neg h, le_refl]
  refine (F.total_le_tiledShared t tags slots extra hits (fillTail t T)
    (fun i => (ok i).complete)).trans ?_
  exact sum_map_le_rows (List.range 24) _ _ fun j _ =>
    row (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩

#print axioms total_le_amounts
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
