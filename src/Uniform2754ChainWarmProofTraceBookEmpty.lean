import Uniform2754ChainWarmProofTraceNoRetained
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Bulk.Capped.Empty
open Forward.RoundedRates Forward.RoundedRates.Direct.Inverse
open WarmCore.Intake (Occupancy)

structure Col (u q : ℕ) (W : ℕ → Occupancy) (l : List ℕ) : Prop where
  zero : W 6 = fun _ _ _ _ _ _ _ => 0
  upper : ∀ k ≤ q,(Forward.Fast.run (quoteTable grid) u q (2^192) (Forward.RoundedRates.Direct.Inverse.choose W) 6).fallbackWeight k ≤
    (Forward.RoundedRates.Direct.Inverse.fallback grid u q W 6) k
  debit : (List.range (q+1)).map (Forward.RoundedRates.Direct.Inverse.fallback grid u q W 6) = l

def view (r t v : ℕ → Occupancy) (a : Fin 3) := if a=0 then r else if a=1 then t else v
def choice (r t v : ℕ → Occupancy) (a : Fin 3) := Forward.RoundedRates.Direct.Inverse.choose (view r t v a)
def actual (r t v : List ℕ) (a : Fin 3) := if a=0 then r else if a=1 then t else v

def supply (r t v : List ℕ) (x : ℕ → ℚ) : Supply where
  states := ∅
  kept := fun _ _ => 0
  wild := fun a k => (actual r t v a).getD k 0
  fees := Sum.elim (fun _ => 0) x

theorem combine (i : Fin 28) {r t v : ℕ → Occupancy} {a b c : List ℕ}
    (h : 3 ≤ i.val+1)
    (u0 : Col 16 (i.val+1) r a) (u1 : Col 32 (i.val+1) t b) (u2 : Col 64 (i.val+1) v c)
    (x : ℕ → ℚ) (hx : ∀ l ≤ i.val+1,endpointCost i (.inr l) ≤ x l)
    (amount : ℚ) (ok : (supply a b c x).amount i (2^192) ≤ amount) :
    Tight.Witness (2^500) i amount := by
  have cols : ∀ j : Fin 3, Col (Event.width j) (i.val+1) (view r t v j) (actual a b c j) := by
    intro j
    fin_cases j
    · exact u0
    · exact u1
    · exact u2
  have gone : ∀ j : Fin 3,∀ s ∈ (delivered i (choice r t v) j).retained,False :=
    fun j => emptyLast (quoteTable grid) (Event.width j) (i.val+1) (2^192) (view r t v j) (cols j).zero
  refine fastWitness i h (choice r t v) (supply a b c x) ?_ ?_ hx amount ok
  · constructor
    · intro s hs
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
      exact (gone j s hj).elim
    · exact fun j s hs => (gone j s hs).elim
    intro j k hk
    exact ((cols j).upper k hk).trans_eq (Forward.RoundedRates.Direct.Inverse.report (i.val+1) _ _ (cols j).debit k hk)
  simp [supply]

#print axioms combine
