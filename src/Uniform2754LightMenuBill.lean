import Uniform2754LightMenuLeast
import Uniform2754LightTicketBill

/-! UNTESTED. For fixed prefix counts a pointwise cheaper chain
cannot increase the rounded bill. The denominators do not depend on
the menus. This permits cached upper prices at every depth. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3000000

namespace FitMenu

theorem ticket_mono {p r : Menu} (le : ∀ g j, p g j ≤ r g j)
    (u b q : ℕ) (w : Window) : ticketPrice u b q p w ≤ ticketPrice u b q r w := by
  simp only [ticketPrice_eq, recordPrice_eq, slicedPass]
  exact sum_le_sum fun n _ => slice_mono le u b q w false false n

theorem prefix_mono (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    {f g : Window → ℕ} (le : ∀ w, f w ≤ g w) :
    prefixAmount q ordinary wild f ≤ prefixAmount q ordinary wild g := by
  unfold prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_le_sum fun s _ => ?_
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * f w) ≤ (if n == 0 then 0 else n * g w)
  split
  · exact le_rfl
  · exact Nat.mul_le_mul_left _ (le w)

theorem ratio_mono (u q : ℕ) (L : Window → ℕ) (p r : ℕ → Menu)
    (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) (b : ℕ)
    (le : ∀ m ≤ 6, ∀ g j, p m g j ≤ r m g j) :
    let x := ticketRatio u q L p ordinary wild b
    let y := ticketRatio u q L r ordinary wild b
    x.1 ≤ y.1 ∧ x.2 = y.2 := by
  simp only [ticketRatio]
  split
  · exact ⟨le_rfl, rfl⟩
  split
  · refine ⟨?_, rfl⟩
    simp only [ticketRoot, lightSumTo_eq]
    exact sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (ticket_mono (le 6 le_rfl) _ _ _ _))
  · exact ⟨prefix_mono _ _ _ (ticket_mono (le (6-b) (by omega)) u b q), rfl⟩

theorem unit_mono (x y w s : ℕ × ℕ) (h : x.1 ≤ y.1 ∧ x.2 = y.2) :
    leastUnit x w s ≤ leastUnit y w s := by
  unfold leastUnit
  rw [h.2]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.1))) _) _)

private theorem sumBills_le (f g : ℕ → ℕ) (h : ∀ j, f j ≤ g j) (xs : List ℕ) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h j) ih

theorem ceiling_mono (A : TicketInputs) (r : Fin 3 → ℕ → Menu) (t : Fin 28)
    (le : ∀ i, ∀ m ≤ 6, ∀ g j, A.menus i m g j ≤ r i m g j) :
    A.ceiling t ≤ ({ A with menus := r } : TicketInputs).ceiling t := by
  let B : TicketInputs := { A with menus := r }
  have row (b j : ℕ) : (A.bill t b j).2 ≤ (B.bill t b j).2 := by
    simp only [TicketInputs.bill, autoBill]
    apply unit_mono
    simp only [TicketInputs.ratio, B]
    split
    · rename_i hj
      exact ratio_mono (Event.width ⟨j,hj⟩) (t.val+1) A.first _ _ _ _ b (le ⟨j,hj⟩)
    · exact ⟨le_rfl, rfl⟩
  have total : A.total t ≤ B.total t :=
    sumBills_le (fun j => (A.bill t (j/3) (j%3)).2)
      (fun j => (B.bill t (j/3) (j%3)).2)
      (fun j => row (j/3) (j%3)) (List.range 24)
  change A.ceiling t ≤ B.ceiling t
  unfold TicketInputs.ceiling
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right total _) _)

/-- The first source is shared by all three widths. Only start
windows reached by marked states need a cached upper price. -/
def firstCacheSlice (q : ℕ) (first cache : Window → ℕ) (k : ℕ) :=
  prefixSlice q k (fun s => first (Paired.Duty.start s)) cache (fun _ => 0)

theorem firstCache_bound (q : ℕ) (first cache ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (checks : ∀ k ≤ q, firstCacheSlice q first cache k = true) :
    prefixAmount q ordinary wild first ≤ prefixAmount q ordinary wild cache := by
  unfold prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_le_sum fun s hs => ?_
  have le : first (Paired.Duty.start s) ≤ cache (Paired.Duty.start s) := by
    rcases s with ⟨⟨k,x,y,z⟩,a,b,t⟩
    have ok := (memUniverse _ q).mp hs
    simp only [Sound, Counts.size] at ok
    have row := checks k (by omega)
    simp only [firstCacheSlice, prefixSlice, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, add_zero] at row
    exact row x (by omega) y (by omega) z (by omega) a (by omega) b (by omega) t (by omega)
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * first w) ≤ (if n == 0 then 0 else n * cache w)
  split
  · exact le_rfl
  · exact Nat.mul_le_mul_left _ le

theorem firstCache_bill (A : TicketInputs) (t : Fin 28) (cache : Window → ℕ)
    (checks : ∀ k ≤ t.val+1, firstCacheSlice (t.val+1) A.first cache k = true)
    (i : Fin 3) :
    (A.bill t 7 i.val).2 ≤ (({ A with first := cache } : TicketInputs).bill t 7 i.val).2 := by
  simp only [TicketInputs.bill, autoBill]
  apply unit_mono
  simp only [TicketInputs.ratio, dif_pos i.isLt, ticketRatio, if_pos rfl, ↓reduceIte]
  exact ⟨firstCache_bound _ _ _ (A.ordinary i 6) (A.wild i 6) checks, rfl⟩

#print axioms firstCache_bill
#print axioms ceiling_mono
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
