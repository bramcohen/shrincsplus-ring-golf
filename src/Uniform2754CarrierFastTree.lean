import Uniform2754CarrierShift
namespace Uniform2754.CarrierPacked
noncomputable section

def stepTree (y d : ℕ) (f : ℕ → ℕ) (v : ℕ) :=
  if v = 0 then 0 else
  let B := 2^(20*2^d)
  f (v%B) + y^(2^d) * f (v/B)

def fastTree (y d : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) field (stepTree y) d

theorem fast_eq (y d v : ℕ) : fastTree y d v = readTree y d v := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    change stepTree y d (fastTree y d) v = _
    rw [stepTree,readTree]
    split
    · subst v
      have h (k : ℕ) : readTree y k 0 = 0 := by
        induction k with
        | zero => simp [readTree,field]
        | succ k hk => simp [readTree,hk]
      simp [h]
    · simp only [ih]

def fastGrid (d x y : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::vs => fastTree y d v + x * fastGrid d x y vs

theorem fast_grid_eq (d x y : ℕ) (vs : List ℕ) : fastGrid d x y vs = readGrid d x y vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [fastGrid,readGrid,fast_eq,ih]

theorem fast_checked {N n b L d k c : ℕ} {p v : List ℕ}
    (ok : validate b L N n (fun x y => fastGrid d x y p)
      (fun x y => fastGrid d x y v) (fun x => fastTree x k c) = true)
    (q : ℕ) (hq : q < n) : charge N q (grid d p) (grid d v) ≤ (tree k c).coeff q := by
  apply checked_grid (b := b) (L := L) _ q hq
  simpa only [validate,fast_grid_eq,fast_eq] using ok

end
end Uniform2754.CarrierPacked
