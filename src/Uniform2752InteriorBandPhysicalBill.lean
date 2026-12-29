import Uniform2752InteriorBandPreLag
import Uniform2752InteriorBandSiteBill
import Uniform2752InteriorBandFastTransport

/-! Compare a physical incoming bill against one directional
site computation, including the shared first-root allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset Uniform2752InteriorBandTransport Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : Layout ι} {w : Target}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs} {v : List (List ℕ)}

theorem physical_bill (h : Cert K P I v) (pos : Positive K I) (shape : P.shape.length = 8)
    (cert : ∀ z, Certified (I.tables z) z) (first : L.first.val = I.j)
    (A : Finset Slot) (y : ι) (m b f : ℕ) (s : ℕ) (z : Bool)
    (date : (L.atSite y).role.date = s) (guard : decide ((L.atSite y).role = .guard) = z)
    (live : 1024 < I.u * 2^s) (real : w.Realizes L.first (L.atSite y))
    (endpt : (L.atSite y).role = .guard → ∃ a : ℤ, 512 ≤ a ∧ a ≤ 1537 ∧
      Geometry.same (L.atSite y).point.val ((w.pos s).val + a))
    (fee : L.firstFee A y ≤ directFee I s)
    (fit : ∀ t ∈ A.erase L.first, s-t.val ∈ lags z →
      t.val < 36 ∧ t.val < m ∧ enabled b f t.val ∧
      ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, L.donor j ≤ vector (v.getD t.val zero10) K.alpha (slot (p j)))) :
    value (basic I.u I.q s) + (extra I s z : ℚ) +
      (L.firstFee A y + L.transport A L.donor y) ≤
      (site K I (v.take m) s b f z : ℚ) / K.u := by
  let rs := Uniform2752InteriorBandRates.incoming (v.take m) s b f z
  have ok : fullRows rs := h.incoming_size shape m s b f z
  have ready : Ready w L.first (L.atSite y) (pricesAt rs K.alpha) := by
    refine ⟨real,by rwa [date],?_⟩
    rw [date,first]
    intro n hn pre i
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    unfold pricesAt vector
    dsimp only [rs]
    rw [h.no_early_marker _ _ _ _ _ _ lo hi pre i,Nat.cast_zero,zero_div]
  refine le_trans (add_le_add le_rfl (add_le_add fee ?_)) (site_bill pos _ s b f z live)
  subst z
  refine fast_transport (L := L) ok K.alpha A y L.donor ready ?_ (cert _)
  intro t ht
  dsimp only
  rw [date]
  intro hn
  obtain ⟨lt,mt,flag,p,inj,rep,bound⟩ := fit t ht hn
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  refine ⟨p,inj,rep,fun j hj => ⟨L.donor0 j,?_⟩⟩
  unfold pricesAt
  dsimp only [rs]
  rw [active_lag lo hi lt mt flag]
  exact bound j hj

#print axioms physical_bill
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
