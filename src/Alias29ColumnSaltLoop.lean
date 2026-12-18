import Alias29ColumnSaltLaw
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2300
set_option exponentiation.threshold 10000
variable {A D C : Type} [Finite A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [SampleableType (D → Raw)] (idx : A → D)
def reindex : List A → (D → Raw) → (A → Salt) → ((D → Raw) × (A → Salt))
  | [],x,t => (x,t)
  | m::l,x,t => let y := oneSwap (idx m) m x t; reindex l y.1 y.2

theorem reindexLaw (l : List A) (f : (D → Raw) → (A → Salt) → ProbComp C) :
    𝒮[jointDraw (fun x t => f (reindex idx l x t).1 (reindex idx l x t).2)] = 𝒮[jointDraw f] := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    exact (swapLaw (idx m) m (fun x t => f (reindex idx l x t).1 (reindex idx l x t).2)).trans ih

theorem reindexOther (l : List A) (x : D → Raw) (t : A → Salt) (j : D)
    (outside : ∀ m ∈ l, j ≠ idx m) : (reindex idx l x t).1 j = x j := by
  induction l generalizing x t with
  | nil => rfl
  | cons m l ih =>
    simp only [reindex,ih _ _ (fun a h => outside a (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (outside m List.mem_cons_self) _ _

theorem reindexInside (inj : Function.Injective idx) (l : List A) (x : D → Raw) (t : A → Salt)
    (nd : l.Nodup) (a : A) (ha : a ∈ l) :
    start ((reindex idx l x t).1 (idx a)) = t a := by
  induction l generalizing x t with
  | nil => simp at ha
  | cons m l ih =>
    obtain ⟨out,nl⟩ := List.nodup_cons.mp nd
    rw [reindex]
    by_cases e : a = m
    · subst a
      have b (j : A) (hj : j ∈ l) : idx m ≠ idx j := fun e => out ((inj e).symm ▸ hj)
      simp only [reindexOther idx l _ _ _ b,oneSwap,Function.update_self,start_write]
    have b := (List.mem_cons.mp ha).resolve_left e
    simp only [ih _ _ nl b,oneSwap,Function.update_of_ne e]

def insertSalts (x : D → Raw) (t : A → Salt) := (reindex idx (allOf A) x t).1
theorem insertLaw (f : (D → Raw) → ProbComp C) :
    𝒮[($ᵗ (D → Raw)) >>= f] = 𝒮[jointDraw (fun x t => f (insertSalts idx x t))] := by
  refine Eq.trans ?_ (reindexLaw idx (allOf A) (fun x _ => f x)).symm
  apply evalSPMF_bind_congr'
  intro x
  exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
#print axioms insertLaw
#print axioms reindexInside
end
end Short2755.Primary.RootGame.Alias29.External.Projection
