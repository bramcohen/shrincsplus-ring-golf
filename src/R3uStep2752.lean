import R3uOrder2752
import Uniform2752ReaderShortRows
import Uniform2752MaskFirstFacts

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

open ShrincsGolf Alias29.U2754.Images

structure LiveRow (k : Fin 3) (sp : DrawSplit J) (c : Fin (newCT (k.val+1)))
    (zero : (J → Ans) → Prop) where
  Value : Type
  root : RootModel sp.N Value k.succ
  slots : root.T ≤ 2^20
  old : Upper k root.rootOldShortSlot
  completed : ∀ v : J → Ans, zero v →
    let z := (sp.equiv v).1
    (root.rootOf z).Good k.succ → ¬ root.ovfOf z →
    lost (strictHit c) (matchOffer c) (wireAnswer sp v)
      ((root.rootOf z).order k.succ) 14 = false → False

variable {D : Finset Query} {A : Type} {R : RowLayout D A} {H : Set D}
    (hb : Bank.book ⊆ D) {k : Fin 3} (s : Step R H k.val)
    (a : A) (x : D → Ans) (sp : DrawSplit (R.J a))

def ofLists (L : Lists (k.val+1) sp)
    (clear : ∀ v (ok : ¬ L.short (sp.equiv v).1), scan (k.val+1) sp L v ok = false →
      ((s.row hb).e a x,v) ∉ (s.row hb).zeros a) :
    UpperFacts (s.row hb) a x (k.val+1) where
  sp := sp
  short := L.short
  pairs := L.pairs
  carry := L.carry
  loss := L.bound
  issue := clear

def stepFacts (supply : ∀ t c, s.tag hb a x = some (a,t,c) →
    LiveRow k sp c (s.zero a t c)) : UpperFacts (s.row hb) a x (k.val+1) := by
  by_cases active : ∃ t c, s.tag hb a x = some (a,t,c)
  · let t := active.choose
    let c := active.choose_spec.choose
    have tag : s.tag hb a x = some (a,t,c) := active.choose_spec.choose_spec
    let L := supply t c tag
    have price := reader_upper sp L.root (reader_pair_count L.root L.slots) L.old
    refine ofLists hb s a x sp (wireLists sp L.root c price) ?_
    intro v ok win
    rintro ⟨u,d,eq,zero⟩
    change s.tag hb a x = some (a,u,d) at eq
    have both : (t,c) = (u,d) := congrArg Prod.snd (Option.some.inj (tag.symm.trans eq))
    cases both
    have good := unflagged_good (sp := sp) L.root (sp.equiv v).1 ok
    exact L.completed v zero good (fun ov => ok (Or.inr ov))
      (wire_success sp L.root c price v ok win)
  · refine ofLists hb s a x sp (inactive (s.carry hb a x) sp (by omega)) ?_
    rintro v _ _ ⟨t,c,eq,_⟩
    exact active ⟨t,c,eq⟩

#print axioms ofLists
#print axioms stepFacts

end Uniform2752.Reuse.Mask.LogRows
end
