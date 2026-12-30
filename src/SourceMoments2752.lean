import Uniform2754ChainRimBridge
import SourceWalkArithmetic2752
/-! SourceLean2752.md. Share every signed difference among later prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Pool Signed Reentry.Uniform2754.HighSource.Rolling RimArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open SourceWalkArithmetic2752
set_option autoImplicit false
namespace MomentRows

def trim : ℕ → List ℤ → List ℤ
  | 0,_ => []
  | n+1,x => (read x 1 - 256*read x 0) :: trim n x.tail

def row : ℕ → List ℤ → List ℤ
  | 0,_ => []
  | n+1,x => read x 0 :: row n (trim n x)

theorem tail_read (x : List ℤ) (i : ℕ) : read x.tail i = read x (i+1) := by
  cases x <;> simp [read]

theorem trim_read (x : List ℤ) (n i : ℕ) (hi : i < n) :
    read (trim n x) i = read x (i+1) - 256*read x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change read (trim n x.tail) i = _
      rw [ih x.tail i (by omega),tail_read,tail_read]

theorem row_read (y x : List ℤ) (b n i : ℕ) (hi : i < n)
    (prefixEq : ∀ j < n, read x j = read (power b y) j) :
    read (row n x) i = read (power (b+i) y) 0 := by
  induction n generalizing x b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact prefixEq 0 (by omega)
    | succ i =>
      change read (row n (trim n x)) i = _
      rw [show b + (i+1) = b+1+i by omega]
      apply ih (trim n x) (b+1) i (by omega)
      intro j hj
      rw [trim_read x n j hj,power,step,prefixEq (j+1) (by omega),prefixEq j (by omega)]

def ledger (c : ℕ) := row (29-c) ((lookup candidate78 c).map Int.ofNat)

theorem ledger_eq (c i : ℕ) (hi : c+i ≤ 28) :
    (read (ledger c) i).toNat = nums c i := by
  let x := (lookup candidate78 c).map Int.ofNat
  have eq := row_read x x 0 (29-c) i (by omega) (fun _ _ => rfl)
  rw [Nat.zero_add] at eq
  exact congrArg Int.toNat eq

def tick (c i : ℕ) := up (2^74 * (read (ledger c) i).toNat) (denominator i)

theorem tick_le (c i k : ℕ) (hi : c+i ≤ 28) :
    tick c i ≤ k ↔ 2^74 * nums c i ≤ k * denominator i := by
  rw [tick,ledger_eq c i hi,up_le (denominator_pos i)]

theorem tick_covers (c i : ℕ) (hi : c+i ≤ 28) :
    2^74 * nums c i ≤ tick c i * denominator i :=
  (tick_le c i _ hi).mp le_rfl

#print axioms tail_read
#print axioms trim_read
#print axioms row_read
#print axioms ledger_eq
#print axioms tick_le
#print axioms tick_covers
end MomentRows
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
