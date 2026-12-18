import Uniform2754OutsideTripleEdgeFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
private theorem sumMono (S : List ℕ) {f g : ℕ → ℕ} (le : ∀ i, f i ≤ g i) :
    (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (le i) ih

private theorem scanStep (h i r : ℕ) :
    let d := 2^(h-i-1)
    let c := ((r+d)/(2*d))*(2*d)
    Cover.L h i (tile h r i).2 = ↑(c-d) ∧ R h i (tile h r i).2 = ↑(min (2^h) (c+d)) := by
  have a (m n : ℕ) : (↑(m - n) : ℤ) = max 0 ((m:ℤ) - n) := by omega
  have b (m n : ℕ) : (↑(min m n) : ℤ) = min (m:ℤ) n := by omega
  have c (m n : ℕ) : (↑(m/n) : ℤ) = (m:ℤ) / n := by rfl
  dsimp only [Cover.L,R,tile,size]
  rw [a,b]
  simp only [Int.natCast_mul,c,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat]
  constructor <;> congr 1 <;> ring

theorem costScan (h cap n l r : ℕ) :
    countAt 0 h cap n (l-1 : ℤ) r ≤ scan h cap n l r := by
  induction n generalizing l r with
  | zero =>
            rw [countAt,scan]
            have e : ((r:ℤ) = size h) ↔ r = 2^h := by unfold size; norm_cast
            simp only [e, le_refl]
  | succ n ih =>
    rw [countAt,scan]
    split
    next =>
      apply sumMono
      intro i
      dsimp only
      split
      next v =>
        have L' := v.2.1
        rw [(scanStep h i r).1] at L'
        rw [if_pos (by omega), nowEq, (scanStep h i r).2]
        simpa using ih (r+1) (min (2^h) ((((r+2^(h-i-1))/(2*2^(h-i-1)))*(2*2^(h-i-1)))+2^(h-i-1)))
      next => exact Nat.zero_le _
    next w =>
      have e (i : ℕ) : ¬ legal h (l-1:ℤ) r i := by
        intro v
        have p := v.2.2
        have q := (lt_min_iff.mp p).1
        unfold size at q
        have z : (2:ℤ)^h = ↑((2:ℕ)^h) := by push_cast;rfl
        omega
      simp [e]
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
