import TrioWindowPair
import TrioWindowMoment
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
variable {I : Type} [DecidableEq I]
def labels (e : I × I) := ({e.1,e.2} : Finset I)
def edgeCap (e : I × I) : ℚ := if e.1=e.2 then 17 else 2
def rowCap (e : I × I) : ℚ := if e.1=e.2 then 17 else 4
def edgeRate (e : I × I) := if e.1=e.2 then rho else mu
def edge (D : Finset I) (u a o : I → ℕ) (e : I × I) (x : I → Suf) :=
  if e.1=e.2 then single D u a (at40 (o e.1) (x e.1)) (atEnd (o e.1) (x e.1))
  else H (at40 (o e.1) (x e.1)) (atEnd (o e.2) (x e.2))
theorem classBound (R : Finset I) (e : I × I) :
    (∑ f ∈ R ×ˢ R, if labels f=labels e then edgeCap f else 0) ≤ rowCap e := by
  rw [←sum_filter]
  have sub : ((R ×ˢ R).filter fun f => labels f=labels e) ⊆ {e,e.swap} := by
    rintro ⟨j,k⟩ hf
    have h := (mem_filter.mp hf).2
    have eq (l : I) : (l=j ∨ l=k) ↔ (l=e.1 ∨ l=e.2) := by
      simpa [labels] using (show l ∈ labels (j,k) ↔ l ∈ labels e by rw [h])
    have hj := (eq j).mp (Or.inl rfl)
    have hk := (eq k).mp (Or.inr rfl)
    have he := (eq e.1).mpr (Or.inl rfl)
    have hg := (eq e.2).mpr (Or.inr rfl)
    simp [Prod.ext_iff]
    grind
  apply (sum_le_sum_of_subset_of_nonneg sub (fun f _ _ => by unfold edgeCap; split <;> norm_num)).trans
  rcases e with ⟨j,k⟩
  by_cases h : j=k
  · subst k; simp [edgeCap,rowCap]
  simp [edgeCap,rowCap,h,Ne.symm h]
  <;> norm_num

theorem diagonalSum (R : Finset I) (a b : ℚ) :
    (∑ e ∈ R ×ˢ R, if e.1=e.2 then a else b) = R.card*(a+(R.card-1:ℚ)*b) := by
  rw [sum_product]
  have row (j) (hj : j ∈ R) :
      (∑ k ∈ R, if j=k then a else b) = a+(R.card-1:ℚ)*b := by
    have eq (k : I) : (if j=k then a else b) = (if j=k then a-b else 0)+b := by split <;> ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_ite_eq,if_pos hj,sum_const,nsmul_eq_mul]
    ring
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul]

def bound (r : ℚ) := (24+r + r*(rho+(r-1)*mu))^2 + r*(rho*17+(r-1)*(mu*4))
variable [Fintype I] (D R : Finset I) (u a o : I → ℕ)
theorem conditionalEdge (hD : D.card=4) :
    umean (I → Suf) (fun x => (24+R.card + ∑ e ∈ R ×ˢ R, edge D u a o e x)^2) ≤ bound R.card := by
  have boundF (e : I × I) (_ : e ∈ R ×ˢ R) (x) :
      0 ≤ edge D u a o e x ∧ edge D u a o e x ≤ edgeCap e := by
    unfold edge edgeCap
    split
    · exact singleRange D u a hD _ _
    exact Hrange _ _
  have stable (e : I × I) (_ : e ∈ R ×ˢ R) (j) (hj : j ∉ labels e) (x b) :
      edge D u a o e (Function.update x j b)=edge D u a o e x := by
    simp only [labels,mem_insert,mem_singleton,not_or] at hj
    simp [edge,Function.update_of_ne (Ne.symm hj.1),Function.update_of_ne (Ne.symm hj.2)]
  have rate (e : I × I) (_ : e ∈ R ×ˢ R) (j) (hj : j ∈ labels e) (x : I → Suf) :
      umean Suf (fun b => edge D u a o e (Function.update x j b)) ≤ edgeRate e := by
    simp only [labels,mem_insert,mem_singleton] at hj
    by_cases h : e.1=e.2
    · have he : j=e.1 := by grind
      subst j
      simpa only [edge,edgeRate,if_pos h,Function.update_self] using singleRate D u a hD (o e.1)
    rcases hj with rfl|rfl
    · simpa only [edge,edgeRate,if_neg h,Function.update_self,Function.update_of_ne (Ne.symm h)] using
        Hsrc (o e.1) (atEnd (o e.2) (x e.2))
    simpa only [edge,edgeRate,if_neg h,Function.update_self,Function.update_of_ne h] using
        Hdst (at40 (o e.1) (x e.1)) (o e.2)
  apply (edgeMoment (R ×ˢ R) (edge D u a o) labels edgeRate edgeCap
    (fun e _ => ⟨e.1, by simp [labels]⟩) boundF stable rate _ (by positivity)).trans
  unfold bound
  rw [show (∑ e ∈ R ×ˢ R, edgeRate e) = _ from diagonalSum R rho mu,
      ←diagonalSum R (rho*17) (mu*4)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro e _
  have nn : 0 ≤ edgeRate e := by unfold edgeRate; split <;> norm_num [rho,sigma,mu]
  apply (mul_le_mul_of_nonneg_left (classBound R e) nn).trans
  unfold edgeRate rowCap
  split <;> exact le_rfl
#print axioms conditionalEdge
end Window
end
end Short2755.Primary.TrioCross
