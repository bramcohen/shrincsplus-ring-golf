import HeavySiteFirst2752
import Uniform2752LargeSweepSubset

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

def increments (vs : List (Root X)) (y : X) :=
  (vs.map fun v => ∑ x, v.a x * v.edge x y).sum

variable (K : Uniform2752InteriorBandRates.Consts) (v : List (List ℕ)) (b f : ℕ)

def ordinary :=
  (Uniform2752InteriorBandTransport.fast (I.tables z) z
    (Uniform2752InteriorBandRates.incoming v s b f z) : ℚ) / K.alpha

def gross :=
  (Uniform2752InteriorBandRates.site K I v s b f z : ℚ) / K.u +
    correction I.triple z (s-I.j)

theorem price (pos : Positive K I) (live : 1024 < I.u * 2^s)
    (table : I.direct = Frame.allowances I.triple)
    (pre post : List (Root X)) (y : X) (base d : X → ℚ) (D : ℕ)
    (atBase : base y = nonhead I s z D)
    (fee : d y * 2048 ≤ first I.triple z (s-I.j))
    (paid : (increments pre y + increments post y) * 2048 ≤ ordinary I s z K v b f) :
    finalBase post (fun x => finalBase pre base x + d x) y ≤
      (gross I s z K v b f - D) / 2048 := by
  have h := site_bill pos v s b f z live
  have g := first_fee I s z table
  rw [finalBase_sum]
  change finalBase pre base y + d y + increments post y ≤ _
  rw [finalBase_sum]
  change base y + increments pre y + d y + increments post y ≤ _
  rw [atBase,nonhead,exitCap,gross]
  unfold ordinary at paid
  linarith only [h,g,fee,paid]

theorem round {G p : ℚ} {n D : ℕ} (h : p ≤ (G-D)/2048) (le : G ≤ n) :
    p ≤ ((n-D : ℕ) : ℚ)/2048 := by
  have e : (n : ℚ) ≤ ((n-D : ℕ) : ℚ) + D := by
    exact_mod_cast (show n ≤ n-D+D by omega)
  linarith
end Ledger

#print axioms Ledger.price
#print axioms Ledger.round
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
