import Uniform2752ReaderTagFibre
import Uniform2752ReaderKeySlice
import ReaderCompletion2752

/-! A replica of the completed population and an exact product count
on each branch. Empty branches require no reindexing witness. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {I J A B T : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [Nonempty J] [DecidableEq J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (path : ∀ i j, L (i,j) → T)

def completedReplica : Replica (jointSample L path) where
  I := J × Copies L
  out z := pick L path z.1 z.2
  mean := by
    intro f nn
    let v := fun j => umean (Copies L) (fun w => f (pick L path j w))
    have pos : ∀ j, 0 ≤ v j := fun _ => umean_nonneg fun _ => nn _
    rw [jointSample, expectedValue_bind, umean_prod, ← uniformMean v pos]
    apply congrArg (expectedValue (uniform J))
    funext j
    unfold v
    rw [selected_mean]
    exact sampleAt_mean L path j f nn

variable {p : ProbComp T} (pop : Replica p) (mk : A × B → T)

def contains (i : pop.I) : Prop := ∃ v, pop.out i = mk v

def counted (w : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (umean pop.I (fun i => if contains pop mk i then 1 else 0) : ℝ) = w

def independent (r : ProbComp A) (s : ProbComp B) : Prop :=
  Nonempty ↥(univ.filter (contains pop mk)) →
    ∃ (x : Replica r) (y : Replica s) (U : Type) (_ : Fintype U) (_ : Nonempty U)
      (e : ↥(univ.filter (contains pop mk)) ≃ (x.I × y.I) × U),
      ∀ i, pop.out i.val = mk (x.out (e i).1.1,y.out (e i).1.2)

theorem fibre_law [DecidableEq A] [DecidableEq B] (inj : Function.Injective mk)
    {w : ℝ≥0∞} {r : ProbComp A} {s : ProbComp B}
    (mass : counted pop mk w) (prod : independent pop mk r s) (a : A) (b : B) :
    Pr[= mk (a,b) | p] = w * (Pr[= a | r] * Pr[= b | s]) := by
  let _ : Nonempty (A × B) := ⟨(a,b)⟩
  unfold counted at mass
  let obs := fun i => Function.invFun mk (pop.out i)
  have read (i : pop.I) (v : A × B) (h : pop.out i = mk v) : obs i = v := by
    unfold obs
    rw [h, Function.leftInverse_invFun inj v]
  have hit (i : pop.I) : pop.out i = mk (a,b) ↔ contains pop mk i ∧ obs i = (a,b) := by
    constructor
    · exact fun h => ⟨⟨_,h⟩,read i _ h⟩
    · rintro ⟨⟨v,h⟩,e⟩
      rw [h, (read i v h).symm.trans e]
  rw [← atom_mean, pop.mean _ (fun _ => by split <;> simp)]
  simp_rw [hit]
  by_cases ne : Nonempty ↥(univ.filter (contains pop mk))
  · obtain ⟨x,y,U,fin,inh,e,h⟩ := prod ne
    let _ : Fintype U := fin
    let _ : Nonempty U := inh
    rw [← mass]
    exact tag_fibre x y (contains pop mk) obs e (fun i => read i.val _ (h i)) a b
  · have miss (i) : ¬contains pop mk i := fun h =>
      ne ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
    rw [← mass]
    simp [miss, umean]

end
end Uniform2752.Machine.Completion
