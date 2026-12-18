import TrioEarlyPosition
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
namespace Early
variable {q : ℕ} (D : Finset (Fin q)) (m : Fin q → ℕ)
def assigned (n u : ℕ) := supplies (n/2048) (u/2048)
def pairSet (e : Fin q × Fin q) :=
  (candidates m).filter fun n => assigned n (m e.1) ∧ supplies n (m e.2)
def midSet (c : Fin q) (b : Bool) := (candidates m).filter fun n =>
    flippedEnd (n/64) = site b (m c) ∧
       ∃ j k, assigned n (m j) ∧ supplies n (m k) ∧ ¬(j∈D ∧ k∈D)
theorem assignedHalf (n u : ℕ) (hn : n<4194304) (hu : u<4194304) (h : assigned n u) :
    n/4096=u/4096 := by
  change toss (n/2048)%2049=u/2048%2049 ∨ toss (n/2048)%2049=toss (u/2048)%2049 at h
  have small (a : ℕ) (he : a<4194304) : toss (a/2048)<2049 := by unfold toss; omega
  rw [Nat.mod_eq_of_lt (small n hn),Nat.mod_eq_of_lt (small u hu),
    Nat.mod_eq_of_lt (by omega : u/2048<2049)] at h
  unfold toss at h
  omega
theorem four (small : ∀ j, m j<4194304) (e : Fin q × Fin q) : (pairSet m e).card ≤ 4 := by
  let S := pairSet m e
  let f (n : ℕ) := (n/2048%2,flippedEnd n)
  let T := ({m e.2%2049,flippedEnd (m e.2)}:Finset ℕ)
  have maps : Set.MapsTo f ↑S ↑(range 2 ×ˢ T) := by
    intro n hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    exact mem_insert.mpr ((mem_filter.mp hn).2.2.imp_right mem_singleton.mpr)
  have base (n) (hn : n ∈ S) : n/4096=m e.1/4096 :=
    assignedHalf n _ (mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1) (small _) (mem_filter.mp hn).2.1
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy eq
    simp only [f,Prod.mk.injEq] at eq
    have a := (base x hx).trans (base y hy).symm
    exact flipUnique x y (by omega) eq.2
  apply (card_le_card_of_injOn f maps inj).trans
  rw [card_product,card_range]
  have : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  omega
theorem group (hD : D.card=4) (small : ∀ j, m j<4194304) :
    ((candidates m).card:ℚ) ≤ 64 + ∑ c, (((midSet D m c false).card:ℚ)+(midSet D m c true).card) := by
  let T := (D ×ˢ D).biUnion (pairSet m)
  let U := univ.biUnion fun c => midSet D m c false ∪ midSet D m c true
  have sub : candidates m ⊆ T ∪ U := by
    intro x hx
    obtain ⟨⟨j,hj⟩,_,⟨c,hc⟩,⟨k,hk⟩,_⟩ := (mem_filter.mp hx).2
    by_cases both : j∈D ∧ k∈D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨(j,k),mem_product.mpr both,mem_filter.mpr ⟨hx,hj,hk⟩⟩)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨c,mem_univ _,?_⟩
    rcases hc with hc|hc
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hc,j,k,hj,hk,both⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hc,j,k,hj,hk,both⟩)
  have left : T.card ≤ 64 := card_biUnion_le.trans ((sum_le_sum fun e _ => four m small e).trans
    (by simp [card_product,hD]))
  have right : U.card ≤ ∑ c, ((midSet D m c false).card+(midSet D m c true).card) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add left right))
#print axioms group
end Early
end Window
end
end Short2755.Primary.TrioCross
