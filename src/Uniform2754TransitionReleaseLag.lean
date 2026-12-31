import Alias29ContactsPairCarry
import Alias29ContactsPhysicalRun
import Alias29ContactsTable
import Uniform2754HighSourceOrbitMiss
import Mathlib.Data.Nat.Choose.Sum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
 {g : H → Status} {r : H → Choice}
variable {X : Type} {p : X → Path} {key : X → Fin u} {w : Path}
 {S : Finset X} {M : ℚ} {x : X} {a i rad : ℕ} {mark : Bool} {y : Choice}
theorem lag (old : History p key w S b M (.released a i rad mark))
  (hx : x ∈ S) (m : Choice.Matches (p x) w (4*b) y) (d : y.shape ≠ .dark) :
  8 + i + 1 ≤ 4*(b-a) + y.shape.first ∧
  (rad ≤ 2 → 10 + i ≤ 4*(b-a) + y.shape.first) ∧
  (rad ≤ 1 → 11 + i ≤ 4*(b-a) + y.shape.first) := by
 have no := (old.1 x hx).not.mpr (show Status.live (.released a i rad mark) ≠ true from Bool.false_ne_true)
 have z := (current w b m.1).1.not.mp no
 rw [←Choice.outset m] at z
 have back := (Choice.need m (incomingRuns d z)).1
 obtain ⟨_,lt,hi,av,rel,_⟩ := old.2
 let n := 4*b+y.shape.first-(4*a+i+1)
 have eq : 4*b+y.shape.first = 4*a+i+1+n := by unfold n; omega
 rw [eq] at back
 have l := ageDemand (rel x hx) back
 have narrow (h : rad ≤ 2) := ageNarrow (rel x hx) h back
 have := av.1
 unfold n at *
 refine ⟨by omega,fun h => ?_,fun h => ?_⟩
 · have := narrow h
   omega
 have := narrow (by omega)
 omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Release2754
