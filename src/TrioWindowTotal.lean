import TrioWindowEdge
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
variable {I : Type} [DecidableEq I] [Fintype I]
def row (u : ℕ) (a : I → ℕ) (D : Finset I) : ℚ := (keys u (D.image a)).card
theorem rowSum (u : ℕ) (a : I → ℕ) (D : Finset I) :
    row u a D ≤ ∑ j ∈ D, H u (a j) := by
  have sub : keys u (D.image a) ⊆ D.biUnion (fun j => keys u {a j}) := by
    intro k hk
    obtain ⟨h,hk⟩ := mem_filter.mp hk
    obtain ⟨j,hj,e⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨h,mem_singleton.mpr e.symm⟩⟩
  have hc := (card_le_card sub).trans card_biUnion_le
  unfold row H pairCount
  exact_mod_cast hc
theorem rowFixed (u : ℕ) (a : I → ℕ) (D : Finset I) (hD : D.card=4) :
    row u a univ ≤ 6 + ∑ j ∈ Dᶜ, H u (a j) := by
  have sub : keys u (univ.image a) ⊆ keys u (D.image a) ∪ keys u (Dᶜ.image a) := by
    intro k hk
    obtain ⟨h,hk⟩ := mem_filter.mp hk
    obtain ⟨j,_,e⟩ := mem_image.mp hk
    by_cases hj : j ∈ D
    · exact mem_union_left _ (mem_filter.mpr ⟨h,mem_image.mpr ⟨j,hj,e⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,mem_image.mpr ⟨j,mem_compl.mpr hj,e⟩⟩)
  have fixed : (keys u (D.image a)).card ≤ 6 := by
    apply (countBound _ _).trans
    have four : (D.image a).card ≤ 4 := card_image_le.trans hD.le
    have two : (D.image a ∩ range 2).card ≤ 2 := (card_le_card inter_subset_right).trans (card_range _).le
    split <;> omega
  apply le_trans _ (add_le_add le_rfl (rowSum u a Dᶜ))
  unfold row
  exact_mod_cast ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right fixed _)))

theorem rowFree (u : ℕ) (a : I → ℕ) (D : Finset I) (j : I) (hj : j ∈ Dᶜ) :
    row u a univ ≤ 1 + seam u + (∑ k ∈ D, H u (a k)) +
      ∑ k ∈ Dᶜ, if j=k then 0 else H u (a k) := by
  apply (rowSum _ _ _).trans
  rw [←sum_add_sum_compl D]
  have diag := singleCount u (a j)
  have top : H u (a j) ≤ 1 + (seam u:ℚ) := by unfold H; exact_mod_cast diag
  have eq : (∑ k ∈ Dᶜ, H u (a k)) =
      H u (a j) + ∑ k ∈ Dᶜ, if j=k then 0 else H u (a k) := by
    have one : H u (a j)=(∑ k ∈ Dᶜ, if j=k then H u (a k) else 0) := by
      rw [sum_ite_eq,if_pos hj]
    conv_rhs => lhs; rw [one]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun k _ => by split <;> simp
  rw [eq]
  linarith

variable (D : Finset I) (u a o : I → ℕ) (x : I → Suf)
def drawU (j : I) := if j ∈ D then u j else at40 (o j) (x j)
def drawA (j : I) := if j ∈ D then a j else atEnd (o j) (x j)
def covered := ∑ j, row (drawU D u o x j) (drawA D a o x) univ
theorem totalEdge (hD : D.card=4) :
    covered D u a o x ≤ 24+Dᶜ.card + ∑ e ∈ Dᶜ ×ˢ Dᶜ, edge D u a o e x := by
  unfold covered
  rw [←sum_add_sum_compl D]
  let v := drawU D u o x
  let w := drawA D a o x
  let t (j k : I) := if j=k then 0 else H (v j) (w k)
  have fix := sum_le_sum (s:=D) fun j _ => rowFixed (v j) w D hD
  have free := sum_le_sum (s:=Dᶜ) fun j hj => rowFree (v j) w D j hj
  apply (add_le_add fix free).trans
  rw [sum_add_distrib,sum_const,hD,nsmul_eq_mul,sum_comm (s:=D),sum_product]
  have per (j : I) (hj : j ∈ Dᶜ) :
      (∑ k ∈ D, H (v k) (w j)) +
      (1 + (seam (v j):ℚ) + (∑ k ∈ D, H (v j) (w k)) + ∑ k ∈ Dᶜ, t j k) =
      1 + ∑ k ∈ Dᶜ, edge D u a o (j,k) x := by
    have splitEdge (k) (hk : k ∈ Dᶜ) : edge D u a o (j,k) x =
        (if j=k then single D u a (v j) (w j) else 0) + t j k := by
      simp [edge,t,v,w,drawU,drawA,mem_compl.mp hj,mem_compl.mp hk]
      <;> split <;> simp_all
    rw [sum_congr rfl splitEdge,sum_add_distrib,sum_ite_eq,if_pos hj]
    unfold single
    rw [sum_add_distrib]
    have e1 := sum_congr (s₁:=D) rfl fun k hk => show H (v k) (w j)=H (u k) (w j) by simp [v,drawU,hk]
    have e2 := sum_congr (s₁:=D) rfl fun k hk => show H (v j) (w k)=H (v j) (a k) by simp [w,drawA,hk]
    rw [e1,e2]
    ring
  have hall := sum_congr rfl per
  conv_lhs at hall => rw [sum_add_distrib]
  conv_rhs at hall => rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold t at hall
  norm_num at hall ⊢
  linarith
#print axioms totalEdge
end Window
end
end Short2755.Primary.TrioCross
