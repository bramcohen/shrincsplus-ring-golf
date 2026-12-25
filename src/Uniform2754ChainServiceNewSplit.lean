import Uniform2753Reader

namespace Uniform2753.Service
open Uniform2753.Wire Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 50000

/-- One low radix per coordinate, including radix one for high-only fields. -/
def lows : List ℕ :=
  [2^92] ++ List.replicate 132 (2^121) ++ [2^120] ++
  List.replicate 5 1 ++ [2^80] ++ List.replicate 4 (2^96) ++ List.replicate 36 (2^104)

def highs (rs ls : List ℕ) := List.zipWith ceilDiv rs ls
def lower (ls xs : List ℕ) := List.zipWith Nat.mod xs ls
def upper (ls xs : List ℕ) := List.zipWith Nat.div xs ls
def merge (ls lo hi : List ℕ) :=
  List.zipWith Nat.add lo (List.zipWith Nat.mul ls hi)

theorem geometry (a b : Bool) :
    lows.length = (radices a b).length ∧ (∀ l ∈ lows, 0 < l) ∧
    lows.prod = 256^2549 ∧
    (highs (radices a b) lows).prod ≤ 256^204 ∧
    (∀ h ∈ highs (radices a b) lows, 0 < h ∧ h < 2^24) := by
  cases a <;> cases b <;> decide +kernel
#print axioms geometry

theorem splitValid {rs ls xs : List ℕ} (len : ls.length = rs.length)
    (pos : ∀ l ∈ ls, 0 < l) (v : valid rs xs = true) :
    valid ls (lower ls xs) = true ∧ valid (highs rs ls) (upper ls xs) = true ∧
      merge ls (lower ls xs) (upper ls xs) = xs := by
  induction rs generalizing ls xs with
  | nil =>
    have h := valid_length v
    simp only [List.length_nil,List.length_eq_zero_iff] at h len
    subst ls; subst xs
    exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    cases ls with
    | nil => simp at len
    | cons l ls =>
      cases xs with
      | nil => simp [valid] at v
      | cons x xs =>
        obtain ⟨vx,vt⟩ := valid_cons.mp v
        have hl := pos l (by simp)
        obtain ⟨lo,hi,eq⟩ := ih (ls:=ls) (by simpa using len)
          (fun k hk => pos k (List.mem_cons_of_mem _ hk)) vt
        refine ⟨valid_cons.mpr ⟨Nat.mod_lt _ hl,lo⟩,
          valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul hl).mpr (vx.trans_le (ceil_bound _ _ hl)),hi⟩,?_⟩
        exact congrArg₂ List.cons (Nat.mod_add_div x l) eq

theorem unsplit {ls lo hi : List ℕ} (vl : valid ls lo = true)
    (len : hi.length = ls.length) :
    lower ls (merge ls lo hi) = lo ∧ upper ls (merge ls lo hi) = hi := by
  induction ls generalizing lo hi with
  | nil =>
    have h := valid_length vl
    simp only [List.length_nil,List.length_eq_zero_iff] at h len
    subst lo; subst hi
    exact ⟨rfl,rfl⟩
  | cons l ls ih =>
    cases lo with
    | nil => simp [valid] at vl
    | cons x lo =>
      cases hi with
      | nil => simp at len
      | cons y hi =>
        obtain ⟨hx,hlo⟩ := valid_cons.mp vl
        obtain ⟨u,w⟩ := ih hlo (hi:=hi) (by simpa using len)
        have a : (x+l*y)%l = x := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
        have b : (x+l*y)/l = y := by
          rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx),Nat.div_eq_of_lt hx,zero_add]
        exact ⟨congrArg₂ List.cons a u,congrArg₂ List.cons b w⟩
#print axioms splitValid
#print axioms unsplit
end Uniform2753.Service
