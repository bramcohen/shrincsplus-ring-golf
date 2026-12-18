import Uniform2754HighSourceOrbitFirstFactory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
def held (k : Fin 3) (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n)
    (D : Fin n → Option Spot) : Family n :=
  fun a x => H a x ∧ ∀ z, D a=some z → matched f k t g z x

def stamp (D : Fin n → Option Spot) (a : Fin n) : ℕ :=
  match D a with
  | some z => z.1
  | none => 0

theorem freeze {k : Fin 3} {H : Family n}
    (D : Fin n → Option Spot) (vis : ∀ a, Exposed k t (H a))
    (time : ∀ a, t+stamp D a≤46) (a : Fin n) :
    Exposed k (t+stamp D a) (held k f t g H D a) := by
  refine ((vis a).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x b e z ez
  have q : stamp D a=z.1 := by simp [stamp,ez]
  rw [q] at hv
  have lim := time a
  rw [q] at lim
  unfold matched touched
  rw [Wide.start k x v b hv lim]
  exact e z ez

theorem freezePrimary {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ} {xs : Demand n}
    (s : xs∈choices n j i k r y) (l : j < 26)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) :
    Exposed k (j+12) (markedHistory H xs k r j a) := by
  by_cases m : a∈names xs
  · have z := earlyMark s (latestSpec xs m).1
    exact (releaseMark s l vis a).later (by omega)
  exact (releaseFresh vis m).later (by omega)

#print axioms freeze
#print axioms freezePrimary
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
