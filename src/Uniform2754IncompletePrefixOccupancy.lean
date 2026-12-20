import Uniform2754IncompletePrefixVacancy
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

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open OrbitLimits
open _root_.Uniform2754.IncompletePhaseLoss (tighter)

def residual (q t h w : ℕ) := if t+h = 46 then 0 else tighter q (t+h) w

theorem requiredArea {h : ℕ} {g : ℤ} {f : FrameOf} {p : Tapes (Fin q)}
    (lo : 4 ≤ q) (hi : q ≤ 28) (start : 0 < t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024)
    (check : t+h < 46 → ResidualCheck q t h (g*size h).toNat) :
    (g*size h).toNat ≤ residual q t h (g*size h).toNat +
      ∑ z ∈ OrbitLimits.occupied f p t h g, slotWeight g h z := by
  have frontier (x : ℤ) (m : x ∈ OrbitLimits.unpaid f p t h g) : f.openSite p t (46-t) h x := by
    obtain ⟨hy,u⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) x a b).resolve_left u
  refine slotArea.trans (Nat.add_le_add_right ?_ _)
  rw [residual]
  split
  · have z : OrbitLimits.unpaid f p t h g = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x m
      obtain ⟨_,_,e,b⟩ := frontier x m
      rw [show 46-t-h=0 by omega,Contacts.Joined] at e
      exact b e
    simp [z]
  apply vacancies lo hi (check (by omega)) (by omega) (by omega) (by omega) _ _ frontier
  rw [Int.toNat_of_nonneg (Int.mul_pos hg (size_pos h)).le]
  exact filter_subset _ _

#print axioms requiredArea
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
