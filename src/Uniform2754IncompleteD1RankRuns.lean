import Uniform2754IncompleteD1RankRows
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- A run is a 192-bit row with its multiplicity in the next byte. -/
def runLeaf (x : ℕ) : ℕ × ℕ :=
  let n := x / 2^192 % 256
  (n, x % 2^192 * ones 192 n)

def appendRuns (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1+v.1, u.2 % 2^(u.1*192) + 2^(u.1*192) * v.2)

def score (f : ℕ → ℕ) (p : ℕ × ℕ) := ∑ i ∈ range p.1, f (digit 192 i p.2)

theorem scoreLeaf (f : ℕ → ℕ) (x : ℕ) :
    score f (runLeaf x) = x / 2^192 % 256 * f (x % 2^192) := by
  unfold score runLeaf
  dsimp only
  rw [sum_congr rfl (g := fun _ => f (x % 2^192)) (by
    intro i hi
    rw [digitSeed (by decide) (mem_range.mp hi) (Nat.mod_lt _ (by decide))])]
  simp

theorem scoreAppend (f : ℕ → ℕ) (u v : ℕ × ℕ) :
    score f (appendRuns u v) = score f u + score f v := by
  unfold score appendRuns
  dsimp only
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have e : u.1*192 = i*192 + (u.1-i)*192 := by omega
    have dvd : 2^192 ∣ (2:ℕ)^((u.1-i)*192) :=
      Nat.pow_dvd_pow _ (by omega)
    have reduce (x : ℕ) : digit 192 i (x%2^(u.1*192)) = digit 192 i x := by
      rw [digit,e,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd]
      rfl
    rw [←reduce (_ + _),Nat.add_mul_mod_self_left,Nat.mod_mod,reduce]
  · apply sum_congr rfl
    intro i _
    rw [digit,add_mul,pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]
    rfl

#print axioms scoreAppend
#print axioms scoreLeaf
end Uniform2754.SideEval.Wide.RankColumn
