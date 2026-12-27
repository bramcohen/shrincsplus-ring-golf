import Uniform2752WalkGuardMass
import Uniform2752WalkGuardAge

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.1 of the note Uniform2754WorkerThreeWalkGuard (the age guard), from the mass. For a valid
row index `(k,i,g,F,G)` the weights `∑_{c,C} W k i g c F G C` of the state are at most the live mass
`gross (eligible W) q k` (`weights_le_gross`), which is at most the mass of the step
(`gross_le_mass`). With `mass s j < 2^192` and `foldAge_le` this gives `fit_of_mass`:
`foldAge (s.state j) q a b 1 k i g F G < large` for `1 ≤ a ≤ 2016`, `b ≤ 2a`, `q ≤ 28`. Core Lean only. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

theorem le_accumulate (f : Nat → Nat) (n j : Nat) (hj : j < n) : f j ≤ accumulate f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accumulate]
    by_cases he : j = n
    · rw [he]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem weights_le_gross (W : Occupancy) (q k i g F G : Nat)
    (hk : k+i+g ≤ q) (hF : F ≤ min i 1) (hG : G ≤ min g 1) :
    accumulate (fun c => accumulate (fun C => W k i g c F G C) (min c 1+1))
        (q-(k+i+g)+1) ≤ gross (eligible W) q k := by
  unfold gross
  refine Nat.le_trans ?_ (le_accumulate _ (q-k+1) i (by omega))
  refine Nat.le_trans ?_ (le_accumulate _ (q-k-i+1) g (by omega))
  have e : q-k-i-g+1 = q-(k+i+g)+1 := by omega
  rw [e]
  apply accumulate_le
  intro c hc
  refine Nat.le_trans ?_ (le_accumulate _ 2 F (by omega))
  refine Nat.le_trans ?_ (le_accumulate _ (min g 1+1) G (by omega))
  apply accumulate_le
  intro C hC
  have hi : ¬ i < F := by omega
  simp only [eligible, if_neg hi]
  exact Nat.le_refl _

theorem gross_le_mass (s : Setup) (j k : Nat) (hk : k ≤ s.q) :
    gross (eligible (s.state j)) s.q k ≤ mass s j := by
  unfold mass
  exact Nat.le_trans (Nat.le_add_right _ (s.old j k))
    (le_accumulate (fun k => gross (eligible (s.state j)) s.q k + s.old j k) (s.q+1) k (by omega))

theorem fit_of_mass (s : Setup) (j k i g F G a b : Nat) (hq : s.q ≤ 28)
    (hk : k+i+g ≤ s.q) (hF : F ≤ min i 1) (hG : G ≤ min g 1)
    (ha : 1 ≤ a) (ha2 : a ≤ 2016) (hb : b ≤ 2*a) (hm : mass s j < 2^192) :
    foldAge (s.state j) s.q a b 1 k i g F G < large := by
  have h1 := foldAge_le (s.state j) s.q a b k i g F G ha hb
  have h2 := weights_le_gross (s.state j) s.q k i g F G hk hF hG
  have h3 := gross_le_mass s j k (by omega)
  have hM : accumulate (fun c => accumulate (fun C => (s.state j) k i g c F G C) (min c 1+1))
      (s.q-(k+i+g)+1) < 2^192 := Nat.lt_of_le_of_lt (Nat.le_trans h2 h3) hm
  have hp : (5*a)^(s.q-(k+i+g)) ≤ 10080^28 := by
    calc (5*a)^(s.q-(k+i+g)) ≤ 10080^(s.q-(k+i+g)) := Nat.pow_le_pow_left (by omega) _
      _ ≤ 10080^28 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < 10080^28 := by decide
  have hbig : 2^192 * 10080^28 < large := by decide
  calc foldAge (s.state j) s.q a b 1 k i g F G
      ≤ accumulate (fun c => accumulate (fun C => (s.state j) k i g c F G C) (min c 1+1))
          (s.q-(k+i+g)+1) * (5*a)^(s.q-(k+i+g)) := h1
    _ ≤ accumulate (fun c => accumulate (fun C => (s.state j) k i g c F G C) (min c 1+1))
          (s.q-(k+i+g)+1) * 10080^28 := Nat.mul_le_mul_left _ hp
    _ < 2^192 * 10080^28 := Nat.mul_lt_mul_of_pos_right hM hpos
    _ < large := hbig

#print axioms weights_le_gross
#print axioms gross_le_mass
#print axioms fit_of_mass
end WarmCore.Intake.Light
