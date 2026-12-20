import Uniform2754IncompleteGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Secondary
open Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {n t L : ℕ} {f : FrameOf} {p : Tapes (Fin n)}

theorem quarter (lo : 4 ≤ n) (hi : n ≤ 28) (l : 1 ≤ t) (u : t+11 ≤ 46)
    (pos : 0 < L) (cap : L ≤ 8) :
    4*gapLimit n (t+11+height t L) < L*2^height t L := by
  have m := bound lo hi (by omega : 12 ≤ t+11+height t L) (by unfold height; omega)
  by_cases last : t+11+height t L = 46
  · rw [last,gapLimit,if_pos rfl, mul_zero]; positivity
  have h : Nat.clog 2 L ≤ 3 := by interval_cases L <;> decide
  by_cases one : L = 1
  · subst L
    have e : Nat.clog 2 1 = 0 := by decide
    have v : 10 ≤ height t 1 := by unfold height at *; omega
    have w : 1024 ≤ 2^height t 1 := Nat.pow_le_pow_right (by decide : 0 < 2) v
    omega
  have v : 7 ≤ height t L := by unfold height at *; omega
  have w : 128 ≤ 2^height t L := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have z := Nat.mul_le_mul_right (2^height t L) (show 2 ≤ L by omega)
  omega

theorem half (f : FrameOf) (p : Tapes (Fin n)) (g : ℤ) (pos : 0 < g)
    (t h : ℕ) (m : Mark (Fin n)) (early : m.i < h) :
    let D := Many.fields f p t h g
    2*(D.right m-D.left m) ≤ g*size h := by
  let s := size (h-m.i-1)
  have hs : 0 < s := size_pos _
  have eq : size h = 2*size m.i*s := by
    rw [← size_succ,← size_add, show m.i+1+(h-m.i-1)=h by omega]
  have large : 1 ≤ g*size m.i := Int.mul_pos pos (size_pos _)
  simp only [Many.fields,Cover.L]
  rw [eq,← mul_assoc,show g*(2*size m.i) = 2*(g*size m.i) by ring]
  have a : (2*m.x+1)*s = (2*m.x-1)*s+2*s := by ring
  change 2*(min (2*(g*size m.i)*s) ((2*m.x+1)*s) - max 0 ((2*m.x-1)*s)) ≤ 2*(g*size m.i)*s
  by_cases big : 2 ≤ g*size m.i
  · have := mul_le_mul_of_nonneg_right big hs.le
    rw [mul_assoc 2 (g*size m.i)]
    omega
  rw [show g*size m.i=1 by omega,mul_one]
  by_cases neg : m.x ≤ 0
  · have b := mul_le_mul_of_nonneg_right (show 2*m.x+1 ≤ 1 by omega) hs.le
    omega
  have b := mul_le_mul_of_nonneg_right (show 1 ≤ 2*m.x-1 by omega) hs.le
  omega

private theorem nilEnd {α : Type} {D : Band α} {l r d N : ℤ}
    (tr : D.Trail d N l r []) : r = N := by cases tr; rfl

private theorem oneEnd {α : Type} {D : Band α} {l r d N : ℤ} {m : α}
    (tr : D.Trail d N l r [m]) : D.allowed m ∧ D.left m ≤ r+d ∧ D.right m = N := by
  cases tr with
  | take join _ tail => exact ⟨join.1,join.2.1,nilEnd tail⟩

theorem two {g d : ℤ} {h : ℕ} {xs : List (Mark (Fin n))} (pos : 0 < g)
    (small : 4*d < g*size h) (nn : 0 ≤ d)
    (tr : ((Many.fields f p t h g).clip (g*size h-d)).Trail d (g*size h-d) (-1) 0 xs) :
    2 ≤ xs.length := by
  cases xs with
  | nil => have := nilEnd tr; omega
  | cons m ms =>
    cases ms with
    | cons => simp
    | nil =>
      obtain ⟨ok,a,b⟩ := oneEnd tr
      have w := half f p g pos t h m ok.1
      simp only [Band.clip] at a b
      omega

theorem shortList (lo : 4 ≤ n) (hi : n ≤ 28) (l : 1 ≤ t) (u : t+11 < 46)
    (r : Many.roots f p (t+11) (46-(t+11)) L) (pos : 0 < L) (cap : L ≤ 8) :
    let j := height t L
    let d : ℤ := gapLimit n (t+11+j)
    let N : ℤ := L*size j
    ∃ xs, ((Many.fields f p (t+11) j L).clip (N-d)).Trail d (N-d) (-1) 0 xs ∧
      Function.Injective (fun i : Fin xs.length => (xs.get i).key) ∧ 2 ≤ xs.length := by
  have small : 4*(gapLimit n (t+11+height t L):ℤ) < L*size (height t L) := by
    unfold size
    exact_mod_cast quarter lo hi l u.le pos cap
  have w := selected lo hi l u r pos
  dsimp only at w
  rw [min_eq_left (by omega : (gapLimit n (t+11+height t L):ℤ) ≤ L*size (height t L))] at w
  obtain ⟨xs,tr,inj⟩ := w
  exact ⟨xs,tr,inj,two (by omega) small (by omega) tr⟩

#print axioms shortList
#print axioms quarter
#print axioms two
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Secondary
