import Uniform2754HighEndpointColumn

/-! Integer encoding of the elementary symmetric polynomial of the profile rates. -/
namespace Uniform2754.EndColumn
variable {B : ℕ}

def radix : ℕ := 2^576

def rate (a h z i : ℕ) : ℕ :=
  if i < h then 8 else if i < h+z then 4 else if i < a then 2 else 1

def poly (B a h z n : ℕ) :=
  let x := min n h
  let y := min n (h+z)
  let t := min n (max a (h+z))
  (1+8*B)^x * (1+4*B)^(y-x) * (1+2*B)^(t-y) * (1+B)^(n-t)

theorem poly_succ (B a h z n : ℕ) :
    poly B a h z (n+1) = poly B a h z n + rate a h z n * (B * poly B a h z n) := by
  unfold poly rate
  dsimp only
  split_ifs
  · rw [min_eq_left (by omega : n+1 ≤ h), min_eq_left (by omega : n+1 ≤ h+z),
        min_eq_left (by omega : n+1 ≤ max a (h+z)), min_eq_left (by omega : n ≤ h),
        min_eq_left (by omega : n ≤ h+z), min_eq_left (by omega : n ≤ max a (h+z))]
    simp only [Nat.sub_self]
    ring
  · rw [min_eq_right (by omega : h ≤ n+1), min_eq_right (by omega : h ≤ n),
        min_eq_left (by omega : n+1 ≤ h+z), min_eq_left (by omega : n ≤ h+z),
        min_eq_left (by omega : n+1 ≤ max a (h+z)), min_eq_left (by omega : n ≤ max a (h+z)),
        show n+1-h = n-h+1 by omega]
    simp only [Nat.sub_self]
    ring
  · rw [min_eq_right (by omega : h ≤ n+1), min_eq_right (by omega : h ≤ n),
        min_eq_right (by omega : h+z ≤ n+1), min_eq_right (by omega : h+z ≤ n),
        min_eq_left (by omega : n+1 ≤ max a (h+z)), min_eq_left (by omega : n ≤ max a (h+z)),
        show n+1-(h+z) = n-(h+z)+1 by omega]
    simp only [Nat.sub_self]
    ring
  · rw [min_eq_right (by omega : h ≤ n+1), min_eq_right (by omega : h ≤ n),
        min_eq_right (by omega : h+z ≤ n+1), min_eq_right (by omega : h+z ≤ n),
        min_eq_right (by omega : max a (h+z) ≤ n+1), min_eq_right (by omega : max a (h+z) ≤ n),
        show n+1-max a (h+z) = n-max a (h+z)+1 by omega]
    ring

def elem (a h z : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n+1, 0 => elem a h z n 0
  | n+1, d+1 => elem a h z n (d+1) + rate a h z n * elem a h z n d

theorem Column.weaken {d x c w v : ℕ} (p : Column B d x c w) (le : w ≤ v) :
    Column B d x c v := by
  obtain ⟨l,i,e,j,k⟩ := p
  exact ⟨l,i,e,j.trans (Nat.mul_le_mul_right _ le),k.trans le⟩

theorem poly_column (B a h z n d : ℕ) :
    Column B d (poly B a h z n) (elem a h z n d) (9^n) := by
  induction n generalizing d with
  | zero => simpa [poly,elem] using Column.one B d
  | succ n ih =>
    rw [poly_succ]
    have size : 9^n + rate a h z n * 9^n ≤ 9^(n+1) := by
      have le : rate a h z n ≤ 8 := by unfold rate; split_ifs <;> decide
      rw [pow_succ]
      have := Nat.mul_le_mul_right (9^n) le
      omega
    apply Column.weaken _ size
    cases d with
    | zero =>
      simpa only [elem,mul_zero,add_zero] using
        (ih 0).add ((Column.first B (poly B a h z n) (9^n)).scale (rate a h z n))
    | succ d => exact (ih (d+1)).add ((ih d).shift.scale _)

#print axioms poly_column
end Uniform2754.EndColumn
