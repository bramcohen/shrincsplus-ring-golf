import Uniform2754IncompletePathScreen
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

abbrev Steps := List (ℕ × ℕ × ℕ)

def scan (q t u d stop : ℕ) : ℕ → Steps → Bool
  | n, [] => decide (n ≤ stop)
  | n, (a,h,m)::xs =>
    let r := min (2049-a) (n+q-d)
    let M := width n q r
    decide (0 < h ∧ h ≤ 11 ∧ t+h ≤ 45 ∧ 1 ≤ a ∧ (m=0 ∨ h=11) ∧ m ≤ M h ∧
      bill q h (reach u (t+h)) m M (caps q u t h) < a*2^h) && scan q t u d stop (a-1) xs

theorem screened {t u d stop : ℕ} (pos : 0 < q) (t0 : 1 ≤ t) (leaf : q ≤ reach u 46)
    (old : ∀ j, t < j → j ≤ 45 → (known p j).card ≤ reach u j)
    (claim : d ≤ (known p (t-1)).card)
    (n : ℕ) (xs : Steps) (start : (known p t).card ≤ n)
    (check : scan q t u d stop n xs = true) :
    (known p t).card ≤ stop := by
  induction xs generalizing n with
  | nil =>
    rw [scan,decide_eq_true_eq] at check
    exact start.trans check
  | cons x xs ih =>
    obtain ⟨a,h,m⟩ := x
    rw [scan] at check
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨hp,hh,ht,ha,mode,low,c⟩,rec⟩ := check
    apply ih _ _ rec
    by_contra! hi
    have base : a ≤ (known p t).card := by omega
    obtain ⟨_,l,b⟩ := stepLimits p t t0 (by omega)
    have r : (exits (available p (t-1))).card ≤ min (2049-a) (n+q-d) := by
      apply le_min <;> omega
    have k := limit p pos t0 hp ht hh mode low leaf old start r
    exact c.not_ge ((Nat.mul_le_mul_right _ base).trans k)

#print axioms screened
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
