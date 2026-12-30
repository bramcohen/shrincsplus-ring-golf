import RetainTariff2752
import RetainFeeBase2752

namespace RetainPacked2752.Products
set_option autoImplicit false
set_option exponentiation.threshold 65536

private def impulse (a i : Nat) := if i=0 then a else 0

private theorem adjacent (a i k n : Nat) :
    let row := sample (impulse a) i (n+1)
    row.zipWith (fun x y => 2048*x + (if k=0 then 1 else 8)*y) row.tail =
      sample (impulse (2048*a)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h : 2048 * impulse a i + (if k=0 then 1 else 8)*impulse a (i+1) =
        impulse (2048*a) i := by
      cases i <;> simp [impulse]
    have z := congr (congrArg List.cons h) (ih (i+1))
    exact z

private theorem lifted (a i n k len : Nat) :
    triangle (impulse a) i n k len = sample (impulse (2048^n*a)) i len := by
  induction n generalizing k len with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle, ih, Nat.pow_succ, Nat.mul_comm (2048^n) 2048, Nat.mul_assoc 2048]
    exact adjacent (2048^n*a) i k len

private theorem splitSum (f g : Nat → Nat) (m n c : Nat)
    (h : ∀ i, i < n → f (m+i) = g i * c) :
    add f (m+n) = add f m + add g n * c := by
  induction n with
  | zero => simp [add]
  | succ n ih =>
    rw [Nat.add_succ, add, ih (fun i hi => h i (by omega)), h n (by omega), add,
      Nat.add_mul, Nat.add_assoc]

def shortRear (on : Nat) (P : Prices) (ledger : List (List Nat)) (v x : Nat) :=
  let m := min 6 (on+1)
  add (fun j => P v j * 2048^j * asleep (basePrice ledger j) (on-j) (on-j) x) m +
    if x = 0 then add (fun i => P v (m+i)) (on+1-m) * (2048^on * (1020*32400^2)^79)
    else 0

theorem shortRear_eq (on : Nat) (P : Prices) (ledger : List (List Nat)) (v x : Nat) :
    shortRear on P ledger v x = rear on P (basePrice ledger) v x := by
  let m := min 6 (on+1)
  let f := fun j => P v j * 2048^j * asleep (basePrice ledger j) (on-j) (on-j) x
  let a := (1020*32400^2 : Nat)^79
  have h (i : Nat) (hi : i < on+1-m) : f (m+i) = P v (m+i) * impulse (2048^on*a) x := by
    have hj : 6 ≤ m+i := by unfold m at *; omega
    have le : m+i ≤ on := by omega
    have eq : basePrice ledger (m+i) = impulse a := by
      funext u
      simp [basePrice, hj, impulse, a]
    unfold f asleep
    rw [eq, lifted]
    simp only [sample, List.headD_cons, impulse]
    split
    · rw [Nat.mul_assoc, ← Nat.mul_assoc (2048^(m+i)), ← Nat.pow_add, Nat.add_sub_of_le le]
    · simp
  have t := splitSum f (fun i => P v (m+i)) m (on+1-m) (impulse (2048^on*a) x) h
  rw [Nat.add_sub_of_le (show m ≤ on+1 from Nat.min_le_right _ _)] at t
  change add f m + _ = add f (on+1)
  rw [t]
  unfold impulse
  split <;> simp [m, a]

end RetainPacked2752.Products
