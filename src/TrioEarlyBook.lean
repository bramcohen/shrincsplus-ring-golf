import TrioEarlyStart
import TrioEarlyRow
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
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q)
    (b : Bool) (x t : Batch q)
def wires := endings (free D c) (seeds D p c x) t
theorem orig (j) : wires D p c x t j/2048=origins D p c x j := by
  by_cases hj : j ∈ free D c
  · have := (t j).isLt
    simp only [wires,endings,back,seeds,origins,front,if_pos hj]
    omega
  simp [wires,endings,back,seeds,origins,front,hj]
theorem fixed (j) (h : j ∈ D ∨ j=c) : wires D p c x t j=p j := by
  have ne : j ∉ free D c := by rw [freshMem]; tauto
  simp [wires,endings,back,ne,seeds]
def z := site b (p c)
def mids := midSet D (wires D p c x t) c b
def fiber (j k : Fin q) := (mids D p c b x t).filter fun n =>
    assigned n (wires D p c x t j) ∧ supplies n (wires D p c x t k) ∧ ¬(j∈D ∧ k∈D)
def y (j : Fin q) := midPath (origins D p c x j) (z p c b)
def reserve : ℚ := if c∈D then 0 else if b then 2 else 0
theorem smallWire (hp : ∀ j, p j<4194304) (j) : wires D p c x t j<4194304 := by
  have := (x j).isLt
  have := (t j).isLt
  by_cases h : j ∈ free D c <;> simp only [wires,endings,back,seeds,h,if_true,if_false] <;> first | omega | exact hp j
theorem atY (hp : ∀ j, p j<4194304) (j k n) (h : n ∈ fiber D p c b x t j k) :
    n/64=y D p c b x j := by
  obtain ⟨hr,hj,_,_⟩ := mem_filter.mp h
  obtain ⟨hc,hz,_⟩ := mem_filter.mp hr
  rw [fixed D p c x t c (Or.inr rfl)] at hz
  have f := assignedHalf n _ (mem_range.mp (mem_filter.mp hc).1) (smallWire D p c x t hp j) hj
  have a := orig D p c x t j
  exact (midHit _ _ _ (show n/4096=origins D p c x j/2 by rw [←a,Nat.div_div_eq_div_mul]; exact f) hz).1.symm

theorem coverRows (hp : ∀ j, p j<4194304) :
    ((mids D p c b x t).card:ℚ) ≤
      ∑ j ∈ starts D p c x (z p c b), ∑ k, ((fiber D p c b x t j k).card:ℚ) := by
  let M := starts D p c x (z p c b)
  have sub : mids D p c b x t ⊆ M.biUnion fun j => univ.biUnion (fiber D p c b x t j) := by
    intro n hn
    obtain ⟨hc,hz,j,k,hj,hk,ne⟩ := mem_filter.mp hn
    have f := mem_range.mp (mem_filter.mp hc).1
    have e := ((mem_filter.mp hc).2).2.1
    have mem : j ∈ M := by
      rw [fixed D p c x t c (Or.inr rfl)] at hz
      apply admitBatch _ _ _ _ _ _ f _ _ hz
      · simpa only [orig] using e
      · rw [←orig D p c x t j]
        have := smallWire D p c x t hp j
        omega
      · unfold assigned at hj
        simpa only [orig] using hj
    exact mem_biUnion.mpr ⟨j,mem,mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hn,hj,hk,ne⟩⟩⟩
  have h := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum fun j _ => card_biUnion_le)
  exact_mod_cast h
#print axioms coverRows
end Early
end Window
end
end Short2755.Primary.TrioCross
