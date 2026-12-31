import Uniform2752OwnerStops
import SignDirectTape2752

namespace Uniform2752.GiveUp.DirectRows
open Alias29.Shortage (Ans)
open Alias29.SignRetry (exhausted Decision)
open Alias29.SearchCost (lost)
open Alias29.Shortage.Keys.Family (exhausted_eq_lost signer_hdec)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (unitPolicy)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {J : Type} [Fintype J] [DecidableEq J] {i n : ℕ}

open Alias29.Shortage.Keys.Family
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.SearchCost Alias29.Images
open FieldTree FieldTree.Sr FieldTree.Sr.Signer

theorem owner_refusal (c : Fin (newCT 0)) (f : J → Ans) (L : List J) (count : L.length = n)
    (unique : L.Nodup) (k : ℕ) :
    exhausted (unitPolicy 0 c).step n k () (fun j => f (listSeries L count unique j)) =
      lost (gate (layer 4) c.val screenedRanks) (offer 4 c.val) f L k :=
  exhausted_eq_lost _ _ _ _ (signer_hdec (unitPolicy 0 c) c.val (fun _ _ _ => rfl))
    n L count _ (fun _ => rfl) k ()

#print axioms owner_refusal
end
end Uniform2752.GiveUp.DirectRows
