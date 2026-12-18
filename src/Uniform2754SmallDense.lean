import Uniform2754SmallProfile
namespace Uniform2754.Small.Packed.Dense
open Profile Finset
set_option maxHeartbeats 2000000
def slot (x i : ℕ) := (x >>> (96*i)) % 2^96
def signed (x : ℕ) : ℤ := if (x >>> 72) % 2 = 0 then ↑(x >>> 73) else -↑(x >>> 73)
def agrees (x : ℕ) (w : ℤ) (a b c d : ℕ) : Bool :=
  if w=0 then decide (x=0) else
    decide (signed x = w ∧ part x 0 = a ∧ part x 1 = b ∧ part x 2 = c ∧ part x 3 = d)
def value (k m x : ℕ) : ℤ := if x=0 then 0 else term k m x

theorem correct {x a b c d : ℕ} {w : ℤ} (ok : agrees x w a b c d = true) (k m : ℕ) :
    value k m x = w * ((a:ℤ)+2^256*b)^k * ((c:ℤ)+2^256*d)^m := by
  unfold agrees at ok
  split at ok
  · rename_i e; simp [e,of_decide_eq_true ok,value]
  rename_i ne
  obtain ⟨e,ea,eb,ec,ed⟩ := of_decide_eq_true ok
  have nz : x ≠ 0 := by
    rintro rfl
    exact ne (by rw [←e]; rfl)
  rw [value,if_neg nz,←e,←ea,←eb,←ec,←ed]
  unfold term signed
  dsimp only
  split <;> simp [R] <;> ring
end Uniform2754.Small.Packed.Dense
