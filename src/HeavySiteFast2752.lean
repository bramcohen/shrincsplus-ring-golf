import HeavySiteTransport2752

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

variable (K : Uniform2752InteriorBandRates.Consts) (v : List (List ℕ)) (b f : ℕ)
  (L : Layout X) (R : Slot → Root X) (y : X)
  (w : Sieve.Columns.Target)

def rows := Uniform2752InteriorBandRates.incoming v s b f z

structure Fits (ts : List Slot) : Prop where
  nd : ts.Nodup
  skip : L.first ∉ ts
  offers : ∀ t ∈ ts, Offers L R y t
  date : (L.atSite y).role.date = s
  guard : decide ((L.atSite y).role = .guard) = z
  ready : Ready w L.first (L.atSite y) (pricesAt (rows s z v b f) K.alpha)
  ports : ∀ t ∈ ts, s - t.val ∈ lags z →
    ∃ p : X → Port, Set.InjOn p (L.model.sitesOf t) ∧
      (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
      (∀ j ∈ L.model.sitesOf t,
        L.donor j ≤ pricesAt (rows s z v b f) K.alpha (s-t.val) (slot (p j)))

theorem fast_bound (pre post : List (Root X)) (ts : List Slot)
    (eq : pre ++ post = ts.map R) (fit : Fits s z K v b f L R y w ts)
    (ok : fullRows (rows s z v b f)) (cert : Certified (I.tables z) z) :
    (increments pre y + increments post y) * 2048 ≤ ordinary I s z K v b f := by
  refine (two_pass L R y pre post ts eq fit.nd fit.skip fit.offers).trans ?_
  have hz := fit.guard
  subst z
  refine fast_transport (L := L) ok K.alpha ts.toFinset y L.donor fit.ready ?_ cert
  intro t ht
  have mem : t ∈ ts := List.mem_toFinset.mp (mem_of_mem_erase ht)
  dsimp only
  rw [fit.date]
  intro hn
  obtain ⟨p,inj,rep,bd⟩ := fit.ports t mem hn
  exact ⟨p,inj,rep,fun j hj => ⟨L.donor0 j,bd j hj⟩⟩
end Ledger

#print axioms Ledger.fast_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
