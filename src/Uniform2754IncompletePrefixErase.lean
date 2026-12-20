import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Forest
variable {S : Finset (Finset Spot)} {z : Spot}

def tails (z : Spot) (S : Finset (Finset Spot)) := S.image (fun s => s.erase z)

theorem coeffZero (w : Spot → ℚ) (s : Finset Spot) : coeff w s 0 = 1 := by
  have e : s.powerset.filter (fun u => u.card = 0) = {∅} := by
    ext u
    simp only [mem_filter,mem_powerset,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun h => ⟨by rw [h]; exact empty_subset _,h⟩⟩
  rw [coeff,e,sum_singleton,prod_empty]

theorem strip (w : Spot → ℚ) (has : ∀ s ∈ S, z ∈ s) (r : ℕ) :
    ∑ s ∈ S, coeff w s r =
      liftMark (w z) (fun k => ∑ u ∈ tails z S, coeff w u k) r := by
  have inj : Set.InjOn (fun s : Finset Spot => s.erase z) ↑S := by
    intro s hs t ht eq
    exact (insert_erase (has s hs)).symm.trans
      ((congrArg (insert z) eq).trans (insert_erase (has t ht)))
  cases r with
  | zero =>
    simp only [liftMark,tails,sum_image inj,coeffZero]
  | succ r =>
    simp only [liftMark,tails,sum_image inj,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    exact (congrArg (fun a => coeff w a (r+1)) (insert_erase (has s hs)).symm).trans
      (coeffInsert w (notMem_erase z s) r)

#print axioms strip
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
