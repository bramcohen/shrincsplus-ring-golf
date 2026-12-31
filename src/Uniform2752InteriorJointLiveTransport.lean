import Uniform2752InteriorJointDonorFlag
import Uniform2752InteriorHistoryTransport

/-! JointLiveTransport2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset Uniform2752InteriorBandTransport Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Reentry
open InteriorFold.Joint.History Large.Direct Large.Direct.Frame
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {ι : Type} [Fintype ι] {L : Layout ι} {w : Target}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs} {v : List (List ℕ)}
    {k : Fin 3} {q : ℕ} {A R : Finset Slot} {f : Frame} {triple : Bool}

theorem directionalBudget (h : Cert K P I v) (pos : Positive K I) (shape : P.shape.length = 8)
    (cert : ∀ z, Certified (I.tables z) z) (first : L.first.val = I.j)
    (frame : f.t = L.first) (table : I.direct = allowances triple)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (x : InteriorFold.Joint.Desc k q) (a : Batch.Bucket q) (r : Ticket) (mask : x.unresMask = physicalMask k a r)
    (start : x.date.val = L.first.val)
    (active : ∀ t ∈ A ∪ R, unresolved k a r t.val = true)
    (y : ι) (m b d s : ℕ) (z : Bool)
    (date : (L.atSite y).role.date = s) (guard : decide ((L.atSite y).role = .guard) = z)
    (live : 1024 < I.u * 2^s) (small : d < I.q) (real : w.Realizes L.first (L.atSite y))
    (endpt : (L.atSite y).role = .guard → ∃ u : ℤ, 512 ≤ u ∧ u ≤ 1537 ∧
      Geometry.same (L.atSite y).point.val ((w.pos s).val + u))
    (fit : ∀ t ∈ A ∪ R, s-t.val ∈ lags z →
      t.val < m ∧ ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, L.donor j ≤ vector (v.getD t.val zero10) K.alpha (slot (p j)))) :
    localBase I triple s z d + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤
        (site K I (v.take m) s b (flag x b).val z : ℚ) / K.u - d := by
  have j : I.j = f.t.val := by rw [frame,first]
  refine live_budget left right j table pos y s b (flag x b).val d z (v.take m)
    date live small ?_
  let rs := Uniform2752InteriorBandRates.incoming (v.take m) s b (flag x b).val z
  have ok : fullRows rs := h.incoming_size shape m s b (flag x b).val z
  have ready : Ready w L.first (L.atSite y) (pricesAt rs K.alpha) := by
    refine ⟨real,by rwa [date],?_⟩
    rw [date,first]
    intro n hn pre i
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    unfold pricesAt vector
    dsimp only [rs]
    rw [h.no_early_marker _ _ _ _ _ _ lo hi pre i,Nat.cast_zero,zero_div]
  subst z
  refine fast_transport (L := L) ok K.alpha (A ∪ R) y L.donor ready ?_ (cert _)
  intro t ht
  dsimp only
  intro hn
  obtain ⟨ne,mem⟩ := mem_erase.mp ht
  have off : t.val ≠ x.date.val := by rw [start]; exact fun e => ne (Fin.ext e)
  obtain ⟨lt,en⟩ := donorFlag x a r b t.val (L.atSite y) hn mask off (active t mem)
  rw [date] at hn
  obtain ⟨mt,p,inj,rep,bound⟩ := fit t mem hn
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  refine ⟨p,inj,rep,fun u hu => ⟨L.donor0 u,?_⟩⟩
  unfold pricesAt
  dsimp only [rs]
  rw [date,active_lag lo hi lt mt en]
  exact bound u hu

#print axioms directionalBudget
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
