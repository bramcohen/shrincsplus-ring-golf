import Uniform2752InteriorBandGross

/-! The only relevant transport lags are 10 through 19, plus lag 9
for a noncenter guard. Any nonnegative padding is safe for missing
roots. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def lags (guard : Bool) := Ico (if guard then 9 else 10 : ℕ) 20

theorem outside {a b : Site} {t : Slot} (owner : a.role.root = some t)
    (out : b.role.date-t.val ∉ lags (decide (b.role = .guard))) : rate a b = 0 := by
  have zero : excess a b = 0 := by
    by_contra ne
    obtain ⟨_,lo,hi⟩ := donor_window owner ne
    apply out
    simp only [lags,mem_Ico,decide_eq_true_eq]
    split at lo <;> split <;> first | contradiction | omega
  unfold rate
  dsimp only
  simp only [lags,mem_Ico,decide_eq_true_eq] at out
  cases h : a.role <;> rw [h,Role.root] at owner <;> try exact zero
  all_goals
    simp only [Option.some.injEq] at owner
    subst t
    simp only [directRate,outerRate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    split at out <;> split_ifs <;> first | rfl | omega | tauto

theorem gross_nonneg (A : Prices) (pos : ∀ i, 0 ≤ A i) (g : Bool) (n : ℕ) (z : ℤ) :
    0 ≤ gross A g n z := by
  rw [gross_eq]
  exact sum_nonneg fun p _ => mul_nonneg (pos _) (nonneg _ _ _ p)

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem transport_bound (w : Target) (I : Finset Slot) (y : ι)
    (upper : ι → ℚ) (A : ℕ → Prices) (z : ℕ → ℤ) (pos : ∀ n i, 0 ≤ A n i)
    (fit : ∀ t ∈ I.erase L.first,
      let b := L.atSite y
      let n := b.role.date - t.val
      n ∈ lags (decide (b.role = .guard)) →
      z n = column w t b ∧ ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, 0 ≤ upper j ∧ upper j ≤ A n (slot (p j)))) :
    L.transport I upper y ≤
      ∑ n ∈ lags (decide ((L.atSite y).role = .guard)),
        gross (A n) (decide ((L.atSite y).role = .guard)) n (z n) := by
  let b := L.atSite y
  let g := decide (b.role = .guard)
  let lag := fun t : Slot => b.role.date - t.val
  let roots := (I.erase L.first).filter fun t => lag t ∈ lags g
  have active (t : Slot) (ht : t ∈ roots) : t.val < b.role.date := by
    have lo := (mem_Ico.mp (mem_filter.mp ht).2).1
    unfold lag at lo
    split at lo <;> omega
  have inj : Set.InjOn lag roots := by
    intro t ht u hu e
    have := active t ht
    have := active u hu
    unfold lag at e
    exact Fin.ext (by omega)
  unfold Layout.transport
  rw [← sum_subset (show roots ⊆ I.erase L.first from filter_subset _ _) (by
    intro t ht out
    have miss : lag t ∉ lags g := fun h => out (mem_filter.mpr ⟨ht,h⟩)
    refine sum_eq_zero fun i hi => ?_
    have own : (L.atSite i).role.root = some t := (mem_filter.mp hi).2
    rw [outside (b := b) own miss,mul_zero])]
  have sub : roots.image lag ⊆ lags g := image_subset_iff.mpr fun _ ht => (mem_filter.mp ht).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun n _ _ => gross_nonneg _ (pos n) g n (z n)))
  rw [sum_image inj]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,mem⟩ := mem_filter.mp ht
  obtain ⟨eq,p,one,sites,prices⟩ := fit t ht mem
  change z (lag t) = _ at eq
  rw [eq]
  exact gross_bound w t b L _ upper _ (pos _) p one sites prices

#print axioms transport_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
