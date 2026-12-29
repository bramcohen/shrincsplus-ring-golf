import Uniform2752InteriorBandPhysicalPath

/-! A single path bound suffices for the physical incoming budget. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] {L : Layout ι} {w : Target} {A : ℕ → Prices}

theorem physical_transport (I : Finset Slot) (y : ι) (upper : ι → ℚ)
    (h : Ready w L.first (L.atSite y) A) (pos : ∀ n i, 0 ≤ A n i)
    (fit : ∀ t ∈ I.erase L.first,
      let b := L.atSite y
      let n := b.role.date - t.val
      n ∈ lags (decide (b.role = .guard)) →
      ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, 0 ≤ upper j ∧ upper j ≤ A n (slot (p j))))
    {J : ℚ} {F : ℕ → ℚ} (bound : Bounds A (decide ((L.atSite y).role = .guard)) J F) :
    L.transport I upper y ≤ early A (decide ((L.atSite y).role = .guard)) +
      J + ∑ n ∈ Ico 14 20, F n := by
  let b := L.atSite y
  let g := decide (b.role = .guard)
  refine (transport_bound L w I y upper A (relative w b) pos ?_).trans
    (path_bound A g (relative w b) J F ?_ ?_)
  · intro t ht
    dsimp only
    intro hn
    refine ⟨?_,fit t ht hn⟩
    have lag : b.role.date - t.val ∈ lags g := hn
    have lo := (mem_Ico.mp lag).1
    have le : t.val ≤ b.role.date := by split at lo <;> omega
    change relative w b (b.role.date-t.val) = column w t b
    unfold relative Target.relative column origin
    rw [Nat.sub_sub_self le]
  · obtain ⟨z,code,pair,init,eq⟩ := choose_path h
    exact eq.le.trans (bound.short z init code pair)
  intro n hn
  exact bound.long n hn _ (Int.emod_nonneg _ (by decide)) (by
    unfold relative Target.relative
    omega)

#print axioms physical_transport
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
