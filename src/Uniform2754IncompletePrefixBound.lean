import Uniform2754IncompletePrefixErase
import Uniform2754IncompletePrefixPeel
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {g d l y : ℤ} {h c : ℕ} {S : Finset (Finset Spot)} {need : Bool} {w : Spot → ℚ}

private theorem stop (ok : ∀ s ∈ S, valid g h d 0 l y need s) (r : ℕ) :
    ∑ s ∈ S, coeff w s r ≤ replay g h d w 0 l y need r := by
  rw [replay]
  by_cases e : S = ∅
  · rw [e,sum_empty]
    split <;> norm_num
  have eq : S = {∅} := by
    obtain ⟨s,m⟩ := nonempty_iff_ne_empty.mpr e
    have a := card_eq_zero.mp (ok s m).1
    exact eq_singleton_iff_unique_mem.mpr ⟨a ▸ m,fun t ht => card_eq_zero.mp (ok t ht).1⟩
  obtain ⟨_,last,xs,z,tr⟩ := ok ∅ (by rw [eq]; exact mem_singleton_self _)
  have no : need = false := by
    cases need with
    | false => rfl
    | true => obtain ⟨x,m,_⟩ := last rfl; exact (notMem_empty x m).elim
  have nil : xs = [] := by simpa using z
  subst xs
  cases tr with
  | done finish =>
    rw [eq,sum_singleton]
    cases r <;> simp [coeff,sum_filter,finish,no]

theorem bound (nn : ∀ z, 0 ≤ w z) (ok : ∀ s ∈ S, valid g h d c l y need s) (r : ℕ) :
    ∑ s ∈ S, coeff w s r ≤ replay g h d w c l y need r := by
  induction c generalizing S l y need r with
  | zero => exact stop ok r
  | succ c ih =>
    choose! head maps mem tail using fun s hs => peel (ok s hs)
    rw [replay,←sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun z _ => ?_
    let T := S.filter (fun s => head s = z)
    have has : ∀ s ∈ T, z ∈ s := by
      intro s hs
      obtain ⟨m,e⟩ := mem_filter.mp hs
      rw [←e]
      exact mem s m
    have after : ∀ s ∈ tails z T, valid g h d c (y+d) ((arcs g h).right z)
        (need && decide (z.1+1 ≠ h)) s := by
      intro u hu
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
      obtain ⟨m,e⟩ := mem_filter.mp hs
      rw [←e]
      exact tail s m
    rw [strip w has]
    cases r with
    | zero => exact ih after 0
    | succ r =>
      exact add_le_add (ih after (r+1)) (mul_le_mul_of_nonneg_left (ih after r) (nn _))

#print axioms bound
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
