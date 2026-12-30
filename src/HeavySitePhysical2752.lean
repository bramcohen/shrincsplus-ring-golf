import HeavySitePlacement2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites Sieve.Columns.Fanout Uniform2752InteriorBandTransport

variable (K : Uniform2752InteriorBandRates.Consts) (v : List (List ℕ)) (b f m : ℕ)
  (L : Layout X) (R : Slot → Root X) (y : X) (p : Path)

structure Route (ts : List Slot) : Prop where
  nd : ts.Nodup
  skip : L.first ∉ ts
  start : L.first.val = I.j
  date : (L.atSite y).role.date = s
  guard : decide ((L.atSite y).role = .guard) = z
  physical : ∀ x, Physical p L.first (L.atSite x)
  mask : ∀ t ∈ ts, ∀ x, (R t).a x =
    if (L.atSite x).role.root = some t then L.donor x else 0
  edge : ∀ t ∈ ts, ∀ x, (R t).edge x y ≤ (connection (L.atSite x) (L.atSite y)).delta
  ports : ∀ t ∈ ts, s - t.val ∈ lags z →
    t.val < m ∧ enabled b f t.val ∧
    ∃ g : X → Port, Set.InjOn g (L.model.sitesOf t) ∧
      (∀ x ∈ L.model.sitesOf t, Represents (target p) t (L.atSite x) (g x)) ∧
      (∀ x ∈ L.model.sitesOf t,
        L.donor x ≤ vector (v.getD t.val zero10) K.alpha (slot (g x)))

theorem route_fits {P : Uniform2752InteriorBandPrice.Consts}
    (c : Cert K P I v) {ts : List Slot} (h : Route I s z K v b f m L R y p ts) :
    Fits s z K (v.take m) b f L R y (target p) ts := by
  have recv := receive_of_role p L.first _ (h.physical y)
  refine ⟨h.nd,h.skip,?_,h.date,h.guard,⟨(h.physical y).real,ready_guard p _ recv,?_⟩,?_⟩
  · intro t ht
    exact masked L R p t y (h.mask t ht) (h.edge t ht)
      (fun x own => send_of_role p L.first _ (h.physical x) t own) recv
  · rw [h.date,h.start]
    intro n hn pre i
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    unfold pricesAt vector rows
    rw [c.no_early_marker _ _ _ _ _ _ lo hi pre i,Nat.cast_zero,zero_div]
  intro t ht lag
  obtain ⟨before,flag,g,inj,rep,bd⟩ := h.ports t ht lag
  obtain ⟨lo,hi⟩ := mem_Ico.mp lag
  have early : t.val < 36 := by
    have limit := (L.atSite y).limit
    rw [h.date] at limit
    split at lo
    · rename_i gz
      have guard : (L.atSite y).role = .guard := of_decide_eq_true (h.guard.trans gz)
      have date := h.date
      rw [guard,Role.date] at date
      omega
    omega
  refine ⟨g,inj,rep,fun x hx => ?_⟩
  unfold pricesAt rows
  rw [active_lag lo hi early before flag]
  exact bd x hx
end Ledger

#print axioms Ledger.route_fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
