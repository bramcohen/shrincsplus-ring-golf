import Uniform2754ChainRepairPhysicalAssign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Nat (factorial)
def scale (P : Census) := P.a.factorial * P.b.factorial * P.c.factorial * P.d.factorial

def residual (last : Bool) (P : Census) (j r k : ℕ) :=
  (P.a+(if last then P.b-j else 0)).factorial *
  (if last then 0 else P.b-j).factorial * (P.c-r+(P.d-k)).factorial

theorem squash (x y : ℕ) : (x+y).choose x * x.factorial * y.factorial=(x+y).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
  rw [Nat.add_sub_cancel_left] at h
  exact h

theorem rearrange (j r k : ℕ) :
    (j+(r+k)).choose j * (r+k).choose r * j.factorial * r.factorial * k.factorial =
    (j+(r+k)).factorial := by
  rw [←squash j (r+k),←squash r k]
  ring

theorem beforeLast (x y : ℕ) (last : Bool) :
    (x+(if last then y else 0)).choose x * x.factorial * y.factorial =
      (x+(if last then y else 0)).factorial * (if last then 0 else y).factorial := by
  cases last <;> simp [squash]

theorem normalize {P : Census} {j r k : ℕ} (b : j≤P.b) (c : r≤P.c) (d : k≤P.d)
    (last : Bool) (D M : ℕ) :
    mult last P D M j r k * scale P =
      D.choose (j+(r+k)-M) * (j+(r+k)).factorial *
        P.b.choose j * P.c.choose r * P.d.choose k * residual last P j r k := by
  unfold mult scale
  rw [←Nat.choose_mul_factorial_mul_factorial b,←Nat.choose_mul_factorial_mul_factorial c,
    ←Nat.choose_mul_factorial_mul_factorial d]
  calc
    _ = D.choose (j+(r+k)-M) *
      ((j+(r+k)).choose j * (r+k).choose r * j.factorial * r.factorial * k.factorial) *
      P.b.choose j * P.c.choose r * P.d.choose k *
      ((P.a+(if last then P.b-j else 0)).choose P.a * P.a.factorial * (P.b-j).factorial *
        ((P.c-r+(P.d-k)).choose (P.c-r) * (P.c-r).factorial * (P.d-k).factorial)) := by ring
    _ = _ := by rw [rearrange,beforeLast,squash,residual]
#print axioms normalize
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

