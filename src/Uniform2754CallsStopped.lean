import Uniform2754CallsLift

/-! Stop the search using a function of the physical packets alone.
Outside the exceptional set it agrees with every completion. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2500

private theorem match_visit {w : Width} {a b : Visit w}
    (h : a.base = b.base) (j : a.below.calls = b.below.calls)
    (k : a.offers = b.offers) (l : a.replay = b.replay) : a = b := by
  cases a with | mk a c d _ e _ =>
    cases b with | mk b f g _ i _ =>
      cases c; cases f
      simp only at h j k l
      subst_vars
      rfl

theorem stopped_eq (w : Width) (p : Place) (x : Bases) (r : Request)
    {h g : Draw} (e : packets h = packets g) (ok : ¬ exception w p x h) :
    examined w p x r h = examined w p x r g ∧ rejected w p x r h = rejected w p x r g := by
  obtain ⟨a,b⟩ := same_tape w p x e
  have q := a (by by_contra z; exact ok (.inl z))
  have y : outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x h) =
      outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x g) := by
    rw [outcome,outcome,b,q.inputs]
  refine ⟨match_visit rfl ?_ ?_ ?_,congrArg Prod.snd y⟩
  · simp only [examined,prefixVisit,scanTrace,y,q.slots]
  · simp only [examined,prefixVisit,y]
  · simp only [examined,prefixVisit,y]

def zeroFill (t : Table) : Draw := Sum.elim t (fun _ => 0)

variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → Request)

def stopped (t : Table) := examined w p (x t) (r t) (zeroFill t)
def lost (t : Table) := rejected w p (x t) (r t) (zeroFill t)

theorem physical_search (mass : Table → ℝ) (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r mass (stopped w p x r) (lost w p x r) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h _ ok := by
    have a := stopped_eq w p (x (packets h)) (r (packets h)) (h:=h) (g:=zeroFill (packets h)) rfl ok
    exact (congrArg Visit.work a.1.symm).le
  loss h _ ok := by
    have a := stopped_eq w p (x (packets h)) (r (packets h)) (h:=h) (g:=zeroFill (packets h)) rfl ok
    rw [a.2]
    exact id

#print axioms stopped_eq
#print axioms physical_search
end
end Uniform2754.Calls.Wire
