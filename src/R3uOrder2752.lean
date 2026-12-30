import R2Models2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.GiveUp.LogRows.Orders (RootModel Upper)
open Uniform2752.GiveUp.LogRows (failed_take)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer refusal)
open Uniform2752.CountScreen (data newCT)
open Uniform2753.CountScreen.Rates (loss)
open ShrincsGolfCandidate.Match (pr)
open Alias29.SearchCost (lost)
open Alias29.SignRetry (exhausted)
variable {J V : Type} [Fintype J] [DecidableEq J] {i : Fin 4}

def wireAnswer (sp : DrawSplit J) (v : J → Ans) (j : Index) : Ans :=
  BitVec.ofFin ((sp.equiv v).2 (toSigner.symm j))

def scan (l : ℕ) (sp : DrawSplit J) (L : Lists l sp) (v : J → Ans)
    (ok : ¬ L.short (sp.equiv v).1) : Bool :=
  exhausted (unitPolicy l L.carry).step (data l).offers 14 ()
    (fun t => BitVec.ofFin ((sp.equiv v).2 (L.pairs _ ok t)))

theorem wire_success (sp : DrawSplit J) (M : RootModel sp.N V i) (c : Fin (newCT i.val))
    (h : pr (fun v => flagged M (sp.equiv v).1) ≤ (loss i.val : ℝ))
    (v : J → Ans) (ok : ¬ flagged M (sp.equiv v).1)
    (win : scan i.val sp (wireLists sp M c h) v ok = false) :
    lost (strictHit c) (matchOffer c) (wireAnswer sp v)
      ((M.rootOf (sp.equiv v).1).order i) 14 = false := by
  let r := M.rootOf (sp.equiv v).1
  have good : r.Good i := unflagged_good (sp := sp) M _ ok
  have eq : scan i.val sp (wireLists sp M c h) v ok =
      lost (strictHit c) (matchOffer c) (wireAnswer sp v)
        ((r.order i).take (data i.val).offers) 14 :=
    refusal c (wireAnswer sp v) _ (r.size i good)
      ((r.unique i good).sublist (List.take_sublist _ _)) 14
  cases e : lost (strictHit c) (matchOffer c) (wireAnswer sp v)
      ((M.rootOf (sp.equiv v).1).order i) 14 with
  | false => rfl
  | true =>
    have bad := eq.trans (failed_take _ _ _ _ _ _ e)
    exact absurd (win.symm.trans bad) (by decide)

#print axioms wire_success
end Uniform2752.Reuse.Mask.LogRows
end
