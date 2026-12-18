import Uniform2754CallsMiddle

/-! One fresh search with physical keys and auxiliary completions.
Allow arbitrary outcomes on exceptional draws, paying the hard work
cap and the full failure event. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf rsd share_merkle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 2600

variable (w : Width) (p : Place) (x : Bases) (r : Request)

def tape (h : Draw) : Tape Node Ans w := (searchReader w p x).get h

theorem tape_law : Fair (tape w p x) := search_law w p x

def exception (h : Draw) : Prop :=
  ¬ Goodn merkleNodeOf rsd (shape w) (tape w p x h).1 ∨ intermediate w p x h

theorem exception_loss : pr (exception w p x) ≤ Shortage.bill w.owners := by
  let e (a : Tape Node Ans w) := ¬ Goodn merkleNodeOf rsd (shape w) a.1
  unfold exception
  refine (pr_or _ _).trans (le_trans ?_ (independent merkleNodeOf rsd balanced w share_merkle))
  refine add_le_add ?_ (middle_loss w p x)
  exact ((tape_law w p x).probability e).le.trans
    (pr_fst (fun a => ¬ Goodn merkleNodeOf rsd (shape w) a)).le

def examined (h : Draw) : Visit w :=
  prefixVisit merkleNodeOf rsd r.good r.anyOffer (tape w p x h)

def rejected (h : Draw) : Bool :=
  (outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x h)).2

/-- Only the good path needs a examined comparison. No assumption on
the correlation of rejection, collision and the realized cost. -/
structure Follows (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
  work : ∀ h, ¬ exception w p x h → (visit h).work ≤ (examined w p x r h).work
  loss : ∀ h, ¬ exception w p x h → fail h → rejected w p x r h

variable {w p x r} {visit : Draw → Visit w} {fail : Draw → Bool}
    (ok : Follows w p x r visit fail)

include ok in
theorem Follows.moment :
    (𝔼 h, R ^ (visit h).work) ≤ (Signing.Sr 0 : ℝ) * R ^ feeAt w := by
  refine transfer merkleNodeOf rsd r.good balanced r.mean visit (tape w p x)
    (fun h => decide (exception w p x h)) (tape_law w p x) ?_ ?_
  · intro h h0
    have he := of_decide_eq_false h0
    exact ⟨by by_contra b; exact he (.inl b), (ok.work h he).trans (prefix_work ..)⟩
  · simpa only [prob,pr,decide_eq_true_eq] using exception_loss w p x

include ok in
theorem Follows.failure : prob fail ≤ (Alt131.pL 0 : ℝ) := by
  let miss (a : Tape Node Ans w) := Goodn merkleNodeOf rsd (shape w) a.1 ∧
    (outcome merkleNodeOf rsd r.good r.anyOffer a).2
  have eq : prob fail = pr (fun h => fail h) := by
    unfold prob pr
    apply expect_congr rfl
    intro h _
    split_ifs <;> simp_all
  rw [eq]
  refine (pr_mono (Q:=fun h => exception w p x h ∨ miss (tape w p x h)) ?_).trans
    ((pr_or _ _).trans ((add_le_add (exception_loss w p x)
      (((tape_law w p x).probability miss).le.trans (r.rejection w))).trans ?_))
  · intro h f
    by_cases e : exception w p x h
    · exact .inl e
    · exact .inr ⟨by by_contra b; exact e (.inl b),ok.loss h e f⟩
  · rw [risk,←add_assoc]
    exact (Offer.failure _ (by cases w <;> decide)).1

include ok in
theorem Follows.charge (extra : Draw → ℕ) (he : ∀ h, extra h ≤ Signing.reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    stage visit extra fail s u ≤ ((Signing.z w.row * Signing.fresh u : ℚ) : ℝ) :=
  fresh_charge visit extra fail he ok.moment ok.failure hs hc hu

variable (w p x r)

def billedVisit (h : Draw) :=
  if exception w p x h then capVisit w else examined w p x r h

def billedFail (h : Draw) := decide (exception w p x h) || rejected w p x r h

theorem reference : Follows w p x r (billedVisit w p x r) (billedFail w p x r) where
  work h e := by rw [billedVisit,if_neg e]
  loss h e := by simp [billedFail,e]

#print axioms exception_loss
#print axioms Follows.moment
#print axioms Follows.failure
#print axioms Follows.charge
#print axioms reference
end
end Uniform2754.Calls.Wire
