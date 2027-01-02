import HeavySitePhysical2752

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

open BandSites Uniform2752InteriorBandTransport
variable (K : Uniform2752InteriorBandRates.Consts) (v : List (List ℕ)) (b f m : ℕ)
  (L : Layout X) (R : Slot → Root X) (y : X) (p : Path)

theorem physical_price {P : Uniform2752InteriorBandPrice.Consts}
    (c : Cert K P I v) (shape : P.shape.length = 8)
    (pos : Positive K I) (live : 1024 < I.u * 2^s)
    (table : I.direct = Frame.allowances I.triple) (cert : Certified (I.tables z) z)
    (pre post : List (Root X)) (ts : List Slot) (eq : pre ++ post = ts.map R)
    (route : Route I s z K v b f m L R y p ts) (base d : X → ℚ) (D n : ℕ)
    (atBase : base y = nonhead I s z D)
    (fee : d y * 2048 ≤ first I.triple z (s-I.j))
    (cap : gross I s z K (v.take m) b f ≤ n) :
    finalBase post (fun x => finalBase pre base x + d x) y ≤ ((n-D : ℕ) : ℚ)/2048 := by
  refine Ledger.round (price I s z K (v.take m) b f pos live table pre post y
    base d D atBase fee ?_) cap
  exact fast_bound I s z K (v.take m) b f L R y (target p) pre post ts eq
    (route_fits I s z K v b f m L R y p c route) (c.incoming_size shape m s b f z) cert
end Ledger

#print axioms Ledger.physical_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
