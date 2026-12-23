import Uniform2754IncompleteD1PackedCore
import Uniform2754IncompleteD1CloseProbe

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (rateDot sparseRates)
set_option Elab.async false

def probePrice (r : Row) (t i : ℕ) (m : Marks) :=
  probeRate (if 8 ≤ t ∧ t < 32 then 8+t%4 else t) t (t == r.last) i m

def probeRow (r : Row) (t : ℕ) (ms : ℕ → Marks) (n w x i : ℕ) :=
  rateDot w n x (sparseRates w n x (fun j => probePrice r t i (ms j)))

theorem moveProbe (r : Row) (t : ℕ) (s : State) (v : Move) (m : Marks)
    (ok : m.active.length ≤ s.center) :
    moveRate r t s v m = probePrice r t (probeIndex s.center v.check) m :=
  probeExact _ _ _ _ _ _ ok

theorem closeRowProbe (r : Row) (t : ℕ) (s : State) (ms : ℕ → Marks) (n w x : ℕ) (v : Move)
    (ok : ∀ i, (ms i).active.length ≤ s.center) :
    closeRow r t s ms n w x v = probeRow r t ms n w x (probeIndex s.center v.check) := by
  unfold closeRow probeRow
  have same : (fun i => moveRate r t s v (ms i)) =
      (fun i => probePrice r t (probeIndex s.center v.check) (ms i)) :=
    funext fun i => moveProbe _ _ _ _ _ (ok i)
  rw [same]

theorem probeUnion {m z : Marks} (h : (m.active ++ m.retired).Perm (z.active ++ z.retired))
    (r : Row) (t i : ℕ) (hi : i < 2) : probePrice r t i m = probePrice r t i z := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
  · simp only [probePrice,probeRate,if_true,maskRateEq,Marks.update,sortUnion h]
  simp only [probePrice,probeRate,if_true,show ¬(1:ℕ) = 0 by decide,if_false,maskRateEq,
    Marks.update,List.cons_append,sortUnion (h.cons (2^(t%4)))]

#print axioms closeRowProbe
#print axioms probeUnion
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
