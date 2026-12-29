import Uniform2752InteriorBandLateSel
import Uniform2752InteriorBandLateCharge

/-! Selection at a late root with the actual charged slot price.
Each marker is paid at its own date before the maximum is taken. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset EndTree Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem forest_age {h b : ℕ} {A : Term} (ha : A ∈ forest h b) {x : Mark} (hx : x ∈ A) :
    x.1 < h := by
  unfold forest at ha
  split at ha
  · simp only [mem_singleton] at ha
    subst A
    simp only [mem_singleton] at hx
    subst x
    simp_all
  exact ((boxes h 0 0 h (by omega) A ha).age x hx).2

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem late_paid {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (pool : ∀ m ∈ L.markers t, m ⊆ S)
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    {K : Consts} {R : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {f : ℕ} (h : Cert K R I v) (ok : Positive K I)
    (hu : 0 < K.unit) (hc : 0 < K.cost) (after : I.j < t.val)
    (late : 36 ≤ t.val) (ht : t.val < 44) (hf : f < 8)
    (cap : (slotAt (rates K R I) t.val f).2 ≤ K.unit)
    (b : ℕ) (k : Mark → ι) (inj : ∀ A ∈ forest (44-t.val) b, Set.InjOn k A)
    (fam : L.markers t = (forest (44-t.val) b).image (fun A => A.image k))
    (same : ∀ A ∈ L.markers t, L.coeff t A = 1)
    (cd : L.cost t P {D} ≤ (site K I (v.take t.val) t.val (t.val/4) f false : ℚ) / K.unit)
    (co : L.cost t P {O} ≤ (site K I (v.take t.val) (t.val+1) (t.val/4) f false : ℚ) / K.unit)
    (pay : ∀ A ∈ forest (44-t.val) b, ∀ x ∈ A, P (k x) / 2048 ≤
      (site K I (v.take t.val) (t.val+2+x.1) (t.val/4) f false : ℚ) / K.unit)
    (ad : L.donor D = 1) (ao : L.donor O = 1) (am : ∀ x ∈ S, L.donor x = 1)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      ((slotAt (rates K R I) t.val f).1 : ℚ) / K.cost * ∏ z ∈ J, L.donor z := by
  obtain ⟨hp,hsmall,bill⟩ := h.late ok hu hc after late ht hf cap
  refine L.late_sel diff distinct hd ho d o pool P pos _ (44-t.val) b
    ((vmax ((window K I (v.take t.val) t.val f).drop 2) : ℚ) / K.unit) ?_ ?_ k inj fam same ?_
    ((add_le_add (add_le_add cd co) le_rfl).trans bill) ad ao am J
  · positivity
  · exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hsmall)
  intro A hA x hx
  have age := forest_age hA hx
  refine (pay A hA x hx).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  exact tail_site K I _ _ _ _ after.le (by omega) (by omega)

#print axioms late_paid
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
