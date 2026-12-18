import Uniform2754ImagesFiber
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem join_inj (a b : List (BitVec 256)) (h : a.length = b.length)
    (e : joinAns a = joinAns b) : a=b := by
  induction a generalizing b with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      rw [joinAns,joinAns] at e
      have p := x.isLt
      have q := y.isLt
      have xy : x = y := BitVec.eq_of_toNat_eq (by omega)
      have t : joinAns xs = joinAns ys := by omega
      rw [xy,ih ys (by simpa using h) t]

def packed (n : ℕ) (x : Fin n → BitVec 256) : Fin (2^(256*n)) :=
  ⟨joinAns (List.ofFn x), by
    have h := joinAns_lt (List.ofFn x)
    rw [List.length_ofFn,show 64*(4*n) = 256*n by ring] at h
    exact h⟩

theorem packed_bij (n : ℕ) : Function.Bijective (packed n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    have e := join_inj (List.ofFn a) (List.ofFn b) (by simp) (congrArg Fin.val h)
    exact List.ofFn_injective e
  · simp [Fintype.card_fun,pow_mul]
#print axioms packed_bij
end Alias29.U2754.Images
