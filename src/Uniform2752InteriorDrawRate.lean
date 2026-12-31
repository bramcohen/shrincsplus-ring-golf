import Uniform2752InteriorParamMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

open Uniform2752InteriorBandSieveUpperRef in
theorem menu_split :
    ((small 22 24 7 92 36).map Prod.fst = some 11) ∧
    ((small 22 23 7 92 36).map Prod.fst = some 12) := by
  decide +kernel

def drawSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (rate : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (rate a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (rate a r))

theorem draw_length {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (rate : Bucket q → Ticket → ℕ) {a : Bucket q} {r : Ticket}
    (e : interiorD k q a r) :
    let A := thinned k a r (deepDate k a r)
    ∃ tail, trial q (rate a r) A = some tail ∧
      Legal q A.card (firstBudget q A) tail.1 ∧
      ((drawSource k q lo hi rate).get a r).length = tail.1 :=
  menuExact lo hi e (rate a r)

#print axioms menu_split
#print axioms draw_length
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
