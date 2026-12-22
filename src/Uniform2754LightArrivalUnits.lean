import Uniform2754LightArrivalInvoice

/-! UNTESTED. Internal ticket amounts use the same certified tables
as the cap tests. The two endpoint formulas are unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def arrivalUnits (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (b : ℕ) (i : Fin 3) :=
  if 1 ≤ b ∧ b ≤ 6 then
    let A := F.cachedInputs t tags
    let q := t.val+1
    let u := Event.width i
    let num := FitMenu.tableAmount u b q (A.menus i (6-b)) (T i b)
      (A.ordinary i (b-1)) (A.wild i (b-1))
    leastUnit (num, 2^192 * advanceUnit u b q (H q)) (billWeight t i.val) (stagePair b)
  else F.compactUnits t tags hits b i

def tiledUnit (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T : Window → ℕ → ℕ → ℕ) :=
  let q := t.val+1
  let u := Event.width i
  let num := FitMenu.tableAmount u b q (A.menus i (6-b)) T
    (A.ordinary i (b-1)) (A.wild i (b-1))
  leastUnit (num, 2^192 * advanceUnit u b q (H q)) (billWeight t i.val) (stagePair b)

theorem tiledUnit_eq (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T : Window → ℕ → ℕ → ℕ) (lo : 1 ≤ b) (hi : b ≤ 6)
    (ok : ∀ k ≤ t.val+1, FitMenu.arrivalSlice (Event.width i) b (t.val+1) T k = true) :
    tiledUnit A t b i T = (A.bill t b i.val).2 := by
  have amount := FitMenu.tableAmount_eq (Event.width i) b (t.val+1) (A.menus i (6-b)) T ok
  simp only [tiledUnit, TicketInputs.bill, autoBill, TicketInputs.ratio, dif_pos i.isLt,
    ticketRatio, if_neg (show b ≠ 7 by omega), if_neg (show b ≠ 0 by omega), amount]

#print axioms tiledUnit_eq

theorem ArrivalInvoice.units {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (ok : F.ArrivalInvoice t tags hits T i) (b : ℕ) :
    F.arrivalUnits t tags hits T b i = F.compactUnits t tags hits b i := by
  unfold arrivalUnits
  split
  · rename_i h
    have nz : b ≠ 0 := by omega
    rw [compactUnits, if_neg nz]
    exact tiledUnit_eq (F.cachedInputs t tags) t b i (T i b) h.1 h.2 (ok.slices b h.1 h.2)
  · rfl

theorem total_le_arrival (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (ok : ∀ i, F.ArrivalInvoice t tags hits T i) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.arrivalUnits t tags hits T (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have eq (b : ℕ) (i : Fin 3) := (ok i).units b
  simp only [eq]
  exact F.total_le_compact t tags hits (fun i => (ok i).compact)

#print axioms total_le_arrival
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
