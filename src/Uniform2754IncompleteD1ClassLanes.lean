import Uniform2754IncompleteD1Lane
import Uniform2754IncompleteD1YoungMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit digitAdd scaleLane shiftDigit)
set_option Elab.async false

def classLane (w x : ℕ) (z : ℕ × ℕ) (a : ℕ) :=
  ∑ h ∈ range 4, if min z.1 h = z.2 then digit w (4*a+h) x else 0

/-- The second evaluation gives the total mass of all lanes, before any carries. -/
def ClassLanes (w x mass : ℕ) (f : ℕ × ℕ → ℕ → ℕ) :=
  mass < 2^w → (∀ i, digit w i x ≤ mass) ∧ ∀ z a, classLane w x z a = f z a

variable {w x y u v : ℕ} {f g : ℕ × ℕ → ℕ → ℕ}

theorem lanesZero (w : ℕ) : ClassLanes w 0 0 (fun _ _ => 0) := by
  intro _
  simp [classLane]

theorem lanesAdd (left : ClassLanes w x u f) (right : ClassLanes w y v g) :
    ClassLanes w (x+y) (u+v) (fun z a => f z a + g z a) := by
  intro small
  obtain ⟨lx,fx⟩ := left (by omega)
  obtain ⟨ly,gy⟩ := right (by omega)
  have each (i : ℕ) := digitAdd (w:=w) (x:=x) (y:=y) i
    (fun j => (Nat.add_le_add (lx j) (ly j)).trans_lt small)
  constructor
  · intro i
    rw [each]
    exact Nat.add_le_add (lx i) (ly i)
  intro z a
  dsimp only
  rw [←fx,←gy,classLane,classLane,classLane,←sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [each]
  split <;> simp

theorem lanesScale (ok : ClassLanes w x u f) (m : ℕ) :
    ClassLanes w (m*x) (m*u) (fun z a => m*f z a) := by
  by_cases zero : m = 0
  · simpa only [zero,zero_mul] using lanesZero w
  intro small
  obtain ⟨bound,read⟩ := ok ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)).trans_lt small)
  have each := scaleLane (w:=w) (a:=m) (x:=x)
    (fun i => (Nat.mul_le_mul_left m (bound i)).trans_lt small)
  constructor
  · intro i
    rw [each]
    exact Nat.mul_le_mul_left m (bound i)
  intro z a
  dsimp only
  rw [←read,classLane,classLane,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [each]
  split <;> simp

#print axioms lanesAdd
#print axioms lanesScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
