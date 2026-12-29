import Uniform2752InteriorBandAdvSum

/-! Local free/forced rows and propagated changes are mixed only
at the first block. Keep the advance and front denominators separate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Change := ℕ × QVec

def mixItem (c : ℕ) (mix : List ℕ) (dv : Change) : ℚ × ℚ :=
  let p := qat dv.2 c
  let w : ℚ := mix.getD dv.1 0
  (p.1*w,p.2*w)

theorem mix_cons (c : ℕ) (mix : List ℕ) (d : Change) (ds : List Change) :
    qmixRow (d::ds) c mix = addPair (mixItem c mix d) (qmixRow ds c mix) := by
  let step := fun p f => addPair p (mixItem c mix f)
  have fold (ls : List Change) (a b : ℚ × ℚ) :
      ls.foldl step (addPair a b) = addPair a (ls.foldl step b) := by
    induction ls generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      simp [step,addPair,add_assoc]
  change ds.foldl step (step (0,0) d) = addPair _ (ds.foldl step (0,0))
  have comm : step (0,0) d = addPair (mixItem c mix d) (0,0) := by simp [step,addPair]
  rw [comm,fold]

theorem mix_bound (c den front : ℕ) (b : Bool) (mix : List ℕ) (ds : List Change)
    (H : ℕ → ℚ) (cost : Change → ℚ)
    (H0 : ∀ d ∈ ds, 0 ≤ H d.1) (cost0 : ∀ d ∈ ds, 0 ≤ cost d)
    (cap : ∀ d ∈ ds, H d.1 ≤ (mix.getD d.1 0 : ℚ) / front)
    (bound : ∀ d ∈ ds, cost d ≤ component b (qat d.2 c) / den) :
    (ds.map fun d => cost d * H d.1).sum ≤
      component b (qmixRow ds c mix) / ((den * front : ℕ) : ℚ) := by
  induction ds with
  | nil => simp [component,qmixRow]
  | cons d ds ih =>
    have paid := mul_le_mul (bound d (by simp)) (cap d (by simp))
      (H0 d (by simp)) ((cost0 d (by simp)).trans (bound d (by simp)))
    have rest := ih (fun i hi => H0 i (by simp [hi])) (fun i hi => cost0 i (by simp [hi]))
      (fun i hi => cap i (by simp [hi])) (fun i hi => bound i (by simp [hi]))
    rw [List.map_cons,List.sum_cons,mix_cons]
    refine (add_le_add paid rest).trans (le_of_eq ?_)
    cases b <;> simp [component,addPair,mixItem,add_div,div_mul_div_comm]

theorem advance_at (op : Op) (V : QFlags) (f c : ℕ) :
    let left := (qlookup V (2*f%8)).getD []
    let right := (qlookup V ((2*f+1)%8)).getD left
    qat (qadvance op V f) c = qadvRow left right (op.getD c []) := by
  simp only [qat,qadvance,List.getD,List.getElem?_map]
  cases op[c]? <;> rfl

theorem scale_at (v : QVec) (den c : ℕ) (b : Bool) :
    component b (qat (qscale den v) c) = component b (qat v c) / den := by
  simp only [qat,qscale,List.getD,List.getElem?_map]
  cases v[c]? <;> cases b <;> simp [component]

#print axioms mix_bound
#print axioms advance_at
#print axioms scale_at
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
