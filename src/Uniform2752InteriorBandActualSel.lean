import Uniform2752InteriorBandActualBound
import Uniform2752InteriorBandOrdinarySel

/-! From the four ordinary price inequalities to selection at an
actual layout root. Only prescribed sets with a possible extension
need a price check. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Sieve.Later Sieve.Columns.Fanout Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem actual_sel {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (u : ℕ) (T : Terms) (fam : L.markers t = family k S T)
    (same : ∀ m ∈ L.markers t, L.coeff t m = Sieve.Later.coeff u T (shape k m))
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x) (H : ℚ) (h0 : 0 ≤ H)
    (p : Kind → ℚ) (p0 : ∀ i, 0 ≤ p i)
    (pay : ∀ x ∈ S, P x / 2048 ≤ p (kind (k x)))
    (plain : L.cost t P {D} + L.cost t P {O} + charge u T p (shape k ∅) ≤ H)
    (direct : L.cost t P {D} ≤ H * L.donor D)
    (outer : L.cost t P {O} ≤ H * L.donor O)
    (marked : ∀ J ⊆ S, J.Nonempty → (∃ m ∈ L.markers t, J ⊆ m) →
      charge u T p (shape k J) ≤ H * ∏ x ∈ J, L.donor x)
    (J : Finset ι) :
    ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, P s / 2048 ≤
      H * ∏ x ∈ J, L.donor x := by
  have bound (A : Finset ι) :
      ∑ m ∈ (L.markers t).filter (fun m => A ⊆ m), L.cost t P m ≤ charge u T p (shape k A) := by
    have h := actual_bound validAt inj u T (fun x => P x / 2048) p p0
      (fun x hx => ⟨div_nonneg (pos x) (by norm_num),pay x hx⟩) A
    rw [← fam] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro m hm
    rw [cost,same m (mem_filter.mp hm).1]
  refine L.ordinary_sel diff distinct hd ho d o ?_ P pos H _ h0 plain direct outer ?_ ?_ J
  · rw [fam]
    exact fun _ hm => mem_powerset.mp (mem_filter.mp hm).1
  · simpa using bound ∅
  intro A sub ne
  by_cases has : ∃ m ∈ L.markers t, A ⊆ m
  · exact (bound A).trans (marked A sub ne has)
  have empty : (L.markers t).filter (fun m => A ⊆ m) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun m hm => has ⟨m,mem_filter.mp hm⟩)
  rw [empty,sum_empty]
  exact mul_nonneg h0 (prod_nonneg fun x _ => L.donor0 x)

#print axioms actual_sel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
