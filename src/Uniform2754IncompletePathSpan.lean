import Uniform2754IncompletePathDiscount
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

theorem combine (x f r b w m l e : ℕ) (pos : 0 < q) (mw : m ≤ w) (le : l ≤ e)
    (step : x ≤ f + l*w) (sum : q*f + r ≤ q*m + q*b)
    (reb : l*(q*m) ≤ r+q*m) : x ≤ b + 2*m + e*(w-m) := by
  have h : l*w = l*m + l*(w-m) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le mw]
  rw [h] at step
  have big := Nat.mul_le_mul_right (w-m) le
  have xs : x ≤ f + (l*m + e*(w-m)) := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  have upper := Nat.mul_le_mul_left q xs
  rw [Nat.mul_left_comm l q m] at reb
  rw [Nat.mul_add,Nat.mul_add] at upper
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 2 m]
  omega

def bill (q h e m : ℕ) (M C : ℕ → ℕ) :=
  q * fees M 0 h + extra q m M C 0 h + 2*m + e*(M h-m)

theorem price (t h e m : ℕ) (M C : ℕ → ℕ)
    (pos : 0 < q) (time : t+h ≤ 46) (compat : m=0 ∨ h=11) (mw : m ≤ M h)
    (cap : ∀ j, j ≤ h → ∀ z, (hits (known p t) j z).card ≤ M j)
    (last : ∀ j < h, ∀ z, counts (mark (known p (t+h))) j z ≤ C j)
    (endCap : (known p (t+h)).card ≤ e) :
    (known p t).card * 2^h ≤ bill q h e m M C := by
  have s := ledger p t (known p t) (known p (t+h)) 0 h m M C (by omega) (by simp)
    (by simpa using cap) last
  rw [start,Nat.add_zero] at s
  have z := earns p (known p (t+h)) t h m compat
  rw [Fintype.card_fin] at z
  exact combine _ _ _ _ _ _ _ _ pos mw endCap (fuelBound _ _ h _ (cap h le_rfl)) s z

#print axioms price
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
