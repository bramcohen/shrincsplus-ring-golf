import Uniform2754HighSourceOrbitObserved
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n d N : ℕ} (r : LateLine n d N) (q : Labels n → Ticket)
def accepted :=
   (∀ i,r.H i (q i)) ∧
   ∃ T ∈ r.pool.powersetCard d,∃ l : Fin d.factorial,∀ i ∈ T,
     (r.p i (q i)).site (r.plan T l i).val.t=(r.plan T l i).val.u

theorem lineNN : 0≤lateSum r.p r.H r.pool d r.plan q := by
  apply sum_nonneg
  intro T _
  apply sum_nonneg
  intro l _
  apply prod_nonneg
  intro i _
  unfold chargeLate
  split <;> exact indPos _

theorem linePays (hit : accepted r q) : 1≤lateSum r.p r.H r.pool d r.plan q := by
  obtain ⟨ok,T,h,l,slots⟩ := hit
  have pos (U : Finset (Labels n)) (a : Fin d.factorial) :
      0 ≤ ∏ i,chargeLate r.p r.H U (r.plan U a) i (q i) := by
    apply prod_nonneg
    intro i _
    unfold chargeLate
    split <;> exact indPos _
  unfold lateSum
  refine le_trans ?_ (single_le_sum (fun U _ => sum_nonneg fun a _ => pos U a) h)
  refine le_trans ?_ (single_le_sum (fun a _ => pos T a) (mem_univ l))
  apply le_of_eq
  symm
  apply prod_eq_one
  intro i _
  by_cases m : i∈T
  · simp [chargeLate,Masks.ind,m,ok i,slots i m]
  simp [chargeLate,Masks.ind,m,ok i]

variable (u : Joint.Query) (a : ℕ) (S : Split n u a d)
theorem sectionPays (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ)
    (w : ℚ) (pos : 0≤w)
    (live : (pairDraw n q).1∈D → 0 < F (pairDraw n q).1 (pairDraw n q).2 →
      F (pairDraw n q).1 (pairDraw n q).2 ≤ w ∧ ∃ j,accepted (S.lines j) q) :
    onSection D F q ≤ w * withLate u a d S q := by
  have nn (j : Fin S.count) := lineNN (S.lines j) q
  have e : 0≤w * withLate u a d S q := mul_nonneg pos (sum_nonneg fun j _ => nn j)
  unfold onSection
  split
  next h =>
    by_cases p : 0<F (pairDraw n q).1 (pairDraw n q).2
    · obtain ⟨r,j,c⟩ := live h p
      refine r.trans (le_mul_of_one_le_right pos ?_)
      exact (linePays _ _ c).trans (single_le_sum (fun x _ => nn x) (mem_univ j))
    exact (le_of_not_gt p).trans e
  exact e
#print axioms sectionPays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
