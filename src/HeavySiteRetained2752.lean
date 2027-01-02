import HeavySiteBits2752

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
variable (K : Uniform2752InteriorBandRates.Consts) (A : Vectors I.j) (f : ℕ)
  (L : Layout X) (R : Slot → Root X) (y : X) (p : Path)

structure Selections (ts : List Slot) : Prop where
  nd : ts.Nodup
  skip : L.first ∉ ts
  start : L.first.val = I.j
  physical : ∀ x, Physical p L.first (L.atSite x)
  mask : ∀ t ∈ ts, ∀ x, (R t).a x =
    if (L.atSite x).role.root = some t then L.donor x else 0
  edge : ∀ t ∈ ts, ∀ x y, (R t).edge x y ≤ (connection (L.atSite x) (L.atSite y)).delta
  ports : ∀ t ∈ ts, t.val < 36 →
    ∃ g : X → Port, Set.InjOn g (L.model.sitesOf t) ∧
      (∀ x ∈ L.model.sitesOf t, Represents (target p) t (L.atSite x) (g x)) ∧
      (∀ x ∈ L.model.sitesOf t, L.donor x ≤ vector (A.v t.val) K.alpha (slot (g x)))

theorem retained_fit {ts : List Slot} (h : Selections I K A L R p ts)
    (date : (L.atSite y).role.date = s) (guard : decide ((L.atSite y).role = .guard) = z)
    (on : ∀ t ∈ ts, s-t.val ∈ lags z → keep I.j s f t.val) :
    Fits s z K (A.select s f) 0 0 L R y (target p) ts := by
  have recv := receive_of_role p L.first _ (h.physical y)
  refine ⟨h.nd,h.skip,?_,date,guard,⟨(h.physical y).real,ready_guard p _ recv,?_⟩,?_⟩
  · intro t ht
    exact masked L R p t y (h.mask t ht) (fun x => h.edge t ht x y)
      (fun x own => send_of_role p L.first _ (h.physical x) t own) recv
  · rw [date,h.start]
    intro n hn pre i
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    unfold pricesAt vector
    rw [A.before s z f n lo hi pre i,Nat.cast_zero,zero_div]
  intro t ht lag
  have early : t.val < 36 := by
    have limit := (L.atSite y).limit
    rw [date] at limit
    have lo := (mem_Ico.mp lag).1
    split at lo
    · rename_i gz
      rw [of_decide_eq_true (guard.trans gz),Role.date] at date
      omega
    omega
  obtain ⟨g,inj,rep,bd⟩ := h.ports t ht early
  refine ⟨g,inj,rep,fun x hx => ?_⟩
  unfold pricesAt
  rw [A.active s z f early (on t ht lag) lag]
  exact bd x hx
end Ledger

#print axioms Ledger.retained_fit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
