import TrioMove
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (i : Fin 31) (p : Phys)
theorem mateNE (x : Phys) : mate x ≠ x :=
  fun h => (sibling 6 x).distinct (congrArg (dest 6) h.symm)
theorem rowTwo (x : Phys) : row (frontKey 2) x = {mate x,x} := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,mateKey _⟩
    · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · rw [card_pair (mateNE x)]
    exact short 2 (by decide) x
theorem groupTwo (x y : Phys) : frontKey 2 x = frontKey 2 y ↔ y = mate x ∨ y=x := by
  have h : y ∈ row (frontKey 2) x ↔ y = mate x ∨ y=x := by
    rw [rowTwo,mem_insert,mem_singleton]
  simpa only [row,mem_filter,mem_univ,true_and] using h
theorem mateEven (N : ℕ) (x : Phys) : frontKey (2*N) x = frontKey (2*N) (mate x) := by
  have e := mateKey x
  unfold frontKey at *
  simp only [Prod.mk.injEq] at *
  exact ⟨e.1,e.2.1,by rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,e.2.2]⟩
variable (B : Fin (load i) → Path) (R : Matrix (load i))
def siblings := ∑ x, single i B R x (mate x)
def earlier := ∑ x, ∑ y, if frontKey 2 x = frontKey 2 y then 0 else single i B R x y
theorem splitMixed : mixed i B R = siblings i B R + earlier i B R := by
  unfold mixed bill pairs
  simp only [siblings,earlier,single,Finset.sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  let a y := single i B R x y
  change ∑ y ∈ univ.erase x, a y = a (mate x) + ∑ y, if frontKey 2 x = frontKey 2 y then 0 else a y
  let g y := if frontKey 2 x = frontKey 2 y then 0 else a y
  have e := sum_erase_add univ g (mem_univ x)
  have gx : g x = 0 := if_pos rfl
  rw [gx,add_zero] at e
  change _ = _ + ∑ y, g y
  rw [←e,←sum_erase_add _ a (mem_erase.mpr ⟨mateNE x,mem_univ _⟩ : mate x ∈ univ.erase x),
      ←sum_erase_add _ g (mem_erase.mpr ⟨mateNE x,mem_univ _⟩ : mate x ∈ univ.erase x)]
  have gm : g (mate x) = 0 := if_pos (mateKey x)
  rw [gm,add_zero,add_comm (a (mate x))]
  congr 1
  apply sum_congr rfl
  intro y hy
  have e := mem_erase.mp hy
  exact (if_neg (mt (groupTwo x y).mp (not_or.mpr ⟨e.1,(mem_erase.mp e.2).1⟩))).symm
theorem booked : amount i (mixed i) = amount i (siblings i) + amount i (earlier i) := by
  unfold amount
  rw [←mul_add,←umean_add]
  congr 1
  apply umean_congr
  intro b
  rw [←umean_add]
  exact umean_congr fun r => splitMixed i b r
theorem groupedCell (hi : layer i = 0) :
    ActiveCert.cell i Shared.price ≤
    amount i (fun b r => cost i b r 2) + amount i (fun b r => far i b r 2) + amount i (lost i) := by
  unfold ActiveCert.cell amount
  rw [byRoute,←mul_add,←mul_add,←umean_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro v
  rw [umean_prod,←umean_add,←umean_add]
  exact umean_mono fun r => localBound i v r 2 hi (by decide)
#print axioms booked
#print axioms groupedCell
end
end Short2755.Primary.TrioCross
