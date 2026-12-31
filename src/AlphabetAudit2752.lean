import Alias29Alphabet
import AlphabetRuns2752
namespace Alias29.Alphabet.Runs
set_option maxRecDepth 30000
set_option exponentiation.threshold 50000

theorem read_head (x : Nat) (xs : List Nat) (h : x < 65536) :
    word (packWords (x::xs)) 0 = x := by
  change ((x + (packWords xs <<< 16)) / 1) % 65536 = x
  rw [Nat.shiftLeft_eq, Nat.div_one]
  omega
#print axioms read_head

theorem read_tail (x : Nat) (xs : List Nat) (h : x < 65536) (j : Nat) :
    word (packWords (x::xs)) (j+1) = word (packWords xs) j := by
  have q : (x + (packWords xs <<< 16)) / 65536 = packWords xs := by
    rw [Nat.shiftLeft_eq]
    omega
  unfold word
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(16*j)), ← Nat.div_div_eq_div_mul]
  change (x + (packWords xs <<< 16)) / 65536 / 2^(16*j) % 65536 = _
  rw [q]
#print axioms read_tail

theorem top_eq : _root_.Alias29.Alphabet.Runs.top = Alias29.Alphabet.top := by rfl
#print axioms top_eq
theorem second_eq : _root_.Alias29.Alphabet.Runs.second = Alias29.Alphabet.second := by rfl
#print axioms second_eq
theorem middle_eq : _root_.Alias29.Alphabet.Runs.middle = Alias29.Alphabet.middle := by rfl
#print axioms middle_eq
theorem last_eq : _root_.Alias29.Alphabet.Runs.last = Alias29.Alphabet.last := by rfl
#print axioms last_eq
theorem guard_eq : _root_.Alias29.Alphabet.Runs.guard = Alias29.Alphabet.guard := by rfl
#print axioms guard_eq
end Alias29.Alphabet.Runs
