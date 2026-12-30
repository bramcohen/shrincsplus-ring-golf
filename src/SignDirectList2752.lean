import Uniform2752OwnerStops
import Uniform2752MaskRows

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

def listSeries (L : List J) (count : L.length = n) (unique : L.Nodup) : Fin n ↪ J where
  toFun j := L.get (j.cast count.symm)
  inj' := by
    intro a b e
    have eq := List.nodup_iff_injective_get.mp unique e
    exact Fin.ext (congrArg (fun j : Fin L.length => j.val) eq)

def matchOffer (c : Fin (newCT i)) := CountScreen.Draw.accept i c.val (fun _ => true)

def strictHit (c : Fin (newCT i)) := CountScreen.Draw.accept i c.val (CarryPath.strict i)

theorem hit_offer (c : Fin (newCT i)) (x : Ans) (ok : strictHit c x = true) :
    matchOffer c x = true := by
  unfold strictHit CountScreen.Draw.accept at ok
  unfold matchOffer CountScreen.Draw.accept
  cases e : CountScreen.Draw.decode i (CountScreen.Draw.read x) with
  | none => rw [e] at ok; contradiction
  | some v =>
    rw [e] at ok
    simp only [Option.any_some,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,by simp⟩

theorem refusal (c : Fin (newCT i)) (f : J → Ans) (L : List J) (count : L.length = n)
    (unique : L.Nodup) (k : ℕ) :
    exhausted (unitPolicy i c).step n k () (fun j => f (listSeries L count unique j)) =
      lost (strictHit c) (matchOffer c) f L k := by
  refine exhausted_eq_lost _ _ _ _ ?_ n L count _ (fun _ => rfl) k ()
  intro m a s x
  have step : (unitPolicy i c).step m a s x =
      (if matchOffer c x then
        if strictHit c x then Decision.issue else Decision.retry ()
        else Decision.skip ()) :=
    (unitPolicy i c).step_accept m a s x
  rw [step]
  cases h : matchOffer c x with
  | true => cases strictHit c x <;> simp
  | false =>
    have no : strictHit c x ≠ true := fun e => Bool.false_ne_true (h.symm.trans (hit_offer c x e))
    simp [no]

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

end
end Uniform2752.GiveUp.DirectRows
