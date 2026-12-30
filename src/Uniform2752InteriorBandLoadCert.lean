import Uniform2752InteriorBandRatesA
import Uniform2752InteriorBandRatesF
import Uniform2752InteriorBandFeeMerge
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandTransportCheck
import Uniform2752InteriorBandTransportCheckG

/-! The band check of any load, with the rates imports only. A `Load` carries the
literal coverage of a load, its tariffs, their merged fee terms
(Uniform2752InteriorBandFeeMerge) and grouped descriptors (Uniform2752InteriorBandGrouped).
`Load.Ok` states the two equalities that make them agree. `ratesL L k c`: the
prices of a band of unit `16 * 2^k` by the direct forward evaluation `ratesA`
(Uniform2752InteriorBandRatesA) on the merged tariffs and descriptors.
`ratesL_eq`: they are `Rates.rates` of the band inputs. -/

namespace Uniform2752InteriorBandLoadCert
open Uniform2752InteriorBandRates
set_option autoImplicit false

def RK : Consts := {}
def PK := Uniform2752InteriorBandTariffCheck.PK

/-- The first-root allowances, as literals. -/
def direct (t : Bool) : List (Nat × Nat) :=
  List.replicate 10 (0,1) ++
  if t then [(7,1),(4,1),(3,1),(1,1)] ++ List.replicate 6 (0,1)
  else [(13,1),(36,1),(12027367,584073),(3528926,194691),(1277971,83439),
    (2776063,194691),(7841077,584073),(905,73),(4992,511),(3328,511)]

structure Load where
  q : Nat
  cover : List Nat
  tar : Nat → Uniform2752InteriorBandPrice.Tariff
  mf : Nat → List Uniform2752InteriorBandPrice.Fee
  D : Descriptor

/-- The band inputs of a load at unit `16 * 2^k`. -/
def inputsL (L : Load) (k : Nat) (c : Bool × Nat × Nat) : Inputs :=
  let (t,e,j) := c
  ⟨16 * 2^k, L.q, e, j, t, direct t, L.cover, L.tar,
   fun guard => if guard then Uniform2752InteriorBandTransportCheckG.FG else Uniform2752InteriorBandTransportCheck.FN⟩

/-- The tariffs with merged fee terms. -/
def tarM (L : Load) (c : Nat) : Uniform2752InteriorBandPrice.Tariff := ⟨L.mf c, (L.tar c).columns⟩

def inputsM (L : Load) (k : Nat) (c : Bool × Nat × Nat) : Inputs :=
  { inputsL L k c with tariffOf := tarM L }

structure Load.Ok (L : Load) : Prop where
  merge : ∀ c, Uniform2752InteriorBandFeeMerge.merge (L.tar c).fees = L.mf c
  group : ∀ c, Uniform2752InteriorBandPrice.group (tarM L c) = L.D c

theorem tables_L (L : Load) (k : Nat) (c : Bool × Nat × Nat) :
    (inputsL L k c).tables false = Uniform2752InteriorBandTransportCheck.FN := by
  obtain ⟨t, e, j⟩ := c; rfl

theorem tables_G (L : Load) (k : Nat) (c : Bool × Nat × Nat) :
    (inputsL L k c).tables true = Uniform2752InteriorBandTransportCheckG.FG := by
  obtain ⟨t, e, j⟩ := c; rfl

theorem tariff_L (L : Load) (k : Nat) (c : Bool × Nat × Nat) : (inputsL L k c).tariffOf = L.tar := by
  obtain ⟨t, e, j⟩ := c; rfl

theorem tariff_M (L : Load) (k : Nat) (c : Bool × Nat × Nat) : (inputsM L k c).tariffOf = tarM L := by
  obtain ⟨t, e, j⟩ := c; rfl

theorem D_eq {L : Load} (hok : L.Ok) (k : Nat) (c : Bool × Nat × Nat) : L.D = descOf (inputsM L k c) :=
  descOf_eq _ _ fun c' => by rw [tariff_M]; exact hok.group c'

/-- The prices of a band, by direct forward evaluation. -/
def ratesL (L : Load) (k : Nat) (c : Bool × Nat × Nat) : Rates :=
  ratesA RK PK (inputsM L k c) L.D

theorem ratesL_eq {L : Load} (hok : L.Ok) (k : Nat) (c : Bool × Nat × Nat) :
    ratesL L k c = rates RK PK (inputsL L k c) :=
  (ratesA_eq RK PK (inputsM L k c) L.D).trans
    (ratesF_tariff RK PK (inputsL L k c) (tarM L) L.D (tables_L L k c) (tables_G L k c) (D_eq hok k c)
      fun c' y => by
        rw [tariff_L]
        exact Uniform2752InteriorBandFeeMerge.price_lit PK (L.tar c') (L.mf c') (hok.merge c') y)

#print axioms ratesL_eq
end Uniform2752InteriorBandLoadCert
