import Routes
import Mathlib.Data.Nat.ModEq
import Whole
open LocalComparison Whole2049 ShrincsGolfCandidate.CodeW
namespace Divergence

def code : List Bool → ℕ
  | [] => 0
  | b::s => b.toNat * 2^s.length + code s

theorem small (s : List Bool) : code s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih => cases b <;> simp [code,pow_succ] <;> omega

theorem unique (s t : List Bool) (l : s.length = t.length) (e : code s = code t) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons b s ih =>
    cases t with
    | nil => simp at l
    | cons c t =>
      simp at l
      have hs := small s
      rw [l] at hs
      have ht := small t
      cases b <;> cases c <;> simp [code,l] at e ⊢ <;> first | omega | exact ih t l e

def endpoint (m x : ℕ) (s : List Bool) := (x * 2^s.length + code s) % m

theorem formula (x : ℕ) (s : List Bool) (hx : x < 2049) :
    walk x s = endpoint 2049 x s := by
  induction s generalizing x with
  | nil => simp [walk,endpoint,code,Nat.mod_eq_of_lt hx]
  | cons b s ih =>
    rw [walk,ih _ (Nat.mod_lt _ (by decide))]
    unfold endpoint
    rw [← Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod, List.length_cons, code, pow_succ]
    congr 1
    ring

theorem injective (m x : ℕ) (s t : List Bool) (l : s.length = t.length)
    (bound : 2^s.length ≤ m) (e : endpoint m x s = endpoint m x t) : s=t := by
  apply unique s t l
  unfold endpoint at e
  rw [← l] at e
  have h : Nat.ModEq m (code s) (code t) := Nat.ModEq.add_left_cancel' _ e
  have ht := small t
  rw [← l] at ht
  exact h.eq_of_lt_of_lt ((small s).trans_le bound) (ht.trans_le bound)

theorem odd (x : ℕ) (hx : x < 2049) (s t : List Bool) (l : s.length = t.length)
    (n : s.length ≤ 11) (e : walk x s = walk x t) : s=t := by
  rw [formula x s hx,formula x t hx] at e
  exact injective _ _ s t l ((Nat.pow_le_pow_right (by decide : 0 < 2) n).trans (by decide)) e

theorem leader (x : ℕ) (s t : List Bool) (l : s.length = t.length)
    (n : s.length ≤ 9) (e : endpoint 512 x s = endpoint 512 x t) : s=t :=
  injective _ _ s t l (Nat.pow_le_pow_right (by decide : 0 < 2) n) e

theorem forget (x y : ℕ) (s : List Bool) (n : 9 ≤ s.length) :
    endpoint 512 x s = endpoint 512 y s := by
  have h : 512 ∣ 2^s.length := pow_dvd_pow 2 n
  have e (z : ℕ) : endpoint 512 z s = code s % 512 := by
    unfold endpoint
    rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _),zero_add]
  rw [e,e]

def zeros (n : ℕ) := List.replicate n false
def high := true :: zeros 10 ++ [true]

theorem sharp (x : ℕ) (hx : x < 2049) :
    (zeros 12).length = 12 ∧ high.length = 12 ∧ code (zeros 12) = 0 ∧ code high = 2049 ∧
    walk x (zeros 12) = walk x high ∧ endpoint 512 x (zeros 12) ≠ endpoint 512 x high := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · rw [formula x _ hx,formula x _ hx]
    change (x * 4096 + 0)%2049 = (x * 4096 + 2049)%2049
    omega
  · change (x * 4096 + 0)%512 ≠ (x * 4096 + 2049)%512
    omega

theorem leaderSharp (x : ℕ) :
    endpoint 512 x (zeros 10) = endpoint 512 x (true :: zeros 9) ∧
    zeros 10 ≠ true :: zeros 9 := by
  refine ⟨?_,by decide⟩
  change (x * 1024 + 0)%512 = (x * 1024 + 512)%512
  omega

def triple (t : Choice) (r : ℕ) :=
  [decide (bit t r 0 = 1), decide (bit t r 1 = 1), decide (bit t r 2 = 1)]

theorem block (t : Choice) (r x : ℕ) (a : 2 ≤ r) (b : r ≤ 12) :
    through t r x (roundL r) = walk x (triple t r) := by
  have l : roundL r = 3 := by unfold roundL; split_ifs <;> omega
  have e (d : ℕ) : (decide (bit t r d = 1)).toNat = bit t r d := by
    have w : bit t r d < 2 := Nat.mod_lt _ (by decide)
    interval_cases bit t r d <;> decide
  simp [l,through,step,next,a,b,show 1 ≤ r by omega,triple,walk,e]

theorem append (s t : List Bool) (x : ℕ) : walk x (s ++ t) = walk (walk x s) t := by
  induction s generalizing x with
  | nil => simp [walk]
  | cons b s ih => simp [walk,ih]

def blocks (t : Choice) (r : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => blocks t r k ++ triple t (r+k)

theorem rounds (t : Choice) (U r k : ℕ) (a : 2 ≤ r) (b : r+k ≤ 13) :
    ownerAt U t (r+k) = walk (ownerAt U t r) (blocks t r k) ∧
    (blocks t r k).length = 3*k := by
  induction k with
  | zero => simp [walk,blocks]
  | succ k ih =>
    obtain ⟨e,l⟩ := ih (by omega)
    rw [Nat.add_succ,ownerAt,block t _ _ (by omega) (by omega),e,blocks,append]
    simp [l,triple,Nat.mul_succ]
def required (x y : ℕ) := (y+2049-(2^11*x)%2049)%2049

theorem forced (x y : ℕ) (hx : x < 2049) (b : Bool) (s : List Bool) (l : s.length = 10)
    (e : walk x (b::s) = y) :
    code (b::s) = required x y ∧ b.toNat = required x y / 1024 := by
  rw [formula x _ hx] at e
  unfold endpoint at e
  rw [List.length_cons,l,Nat.mul_comm x] at e
  have h := small (b::s)
  rw [List.length_cons,l] at h
  have eq : code (b::s) = required x y := by
    unfold required
    norm_num at h e ⊢
    omega
  rw [← eq, code,l]
  have g := small s
  rw [l] at g
  norm_num at g ⊢
  omega

theorem forcedEarly (x z : ℕ) (hx : x < 2049) (b : Bool) (s tail : List Bool)
    (l : s.length + tail.length = 10) (meet : walk x (b::s) = z) :
    b.toNat = required x (walk z tail) / 1024 := by
  apply (forced x (walk z tail) hx b (s ++ tail) (by simpa using l) ?_).2
  rw [← meet,← append,List.cons_append]

theorem suffix (x y : ℕ) (hx : x < 2049) (hy : y < 2049) (s : List Bool)
    (n : 9 ≤ s.length) :
    endpoint 512 x s = endpoint 512 y s ∧ (walk x s = walk y s ↔ x = y) :=
  ⟨forget _ _ _ n,equalSuffix s x y hx hy⟩

#print axioms odd
#print axioms sharp
#print axioms leader
#print axioms leaderSharp
#print axioms suffix
#print axioms rounds
#print axioms forcedEarly
end Divergence
