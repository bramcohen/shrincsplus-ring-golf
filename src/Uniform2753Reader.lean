import Uniform2753Carry
namespace Uniform2753.Wire
open Alt131 Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def readTop (a b : Bool) (bs : List (Fin 256)) (s y digest : ℕ) : Option ℕ := do
  let xs ← unpack a b bs
  let q ← xs[139]?
  if digest < 98791 ∧ y < radix ∧ s < 2^128 then
    checkedJoin s y (digest + 98791*q)
  else none

theorem topBytes {a b : Bool} {xs : List ℕ} (h : valid (radices a b) xs = true)
    (x y seed : ℕ) (hx : x < radix) (hy : y < radix)
    (low : x%524288 = y%524288)
    (field : xs[139]? = some (x/524288/5/98791)) :
    let s := residue x y + 5*(seed%(2^128/5))
    readTop a b (pack a b xs) s y (x/524288/5%98791) = some x := by
  obtain ⟨hs,_,recover⟩ := accepts x y seed low hx
  simp [readTop,(roundtrip h).2,field,hy,Nat.mod_lt _ (show 0 < 98791 by decide),
    Nat.mod_add_div]
  rw [Nat.mul_comm _ T_MSG,Nat.add_comm (T_MSG * _),Nat.mod_add_div] at recover
  exact ⟨hs,recover⟩

theorem topSound {a b : Bool} {bs : List (Fin 256)} {s y digest x : ℕ}
    (h : readTop a b bs s y digest = some x) :
    bs.length = 2753 ∧ x < radix ∧ x%524288 = y%524288 ∧
    residue x y = s%5 ∧ x/524288/5%98791 = digest ∧
    ∃ xs, unpack a b bs = some xs ∧ pack a b xs = bs ∧ xs[139]? = some (x/524288/5/98791) := by
  unfold readTop at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨xs,dec,q,field,h⟩ := h
  split at h
  · rename_i ok
    obtain ⟨hx,lo,quot,res⟩ := accepted h
    have len : bs.length = 2753 := by
      by_contra bad
      simp [unpack,bad] at dec
    refine ⟨len,hx,lo,res,?_,xs,dec,?_,?_⟩
    · rw [quot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ok.1]
    · exact (reverse dec).2
    · rw [quot,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ok.1,zero_add]
      exact field
  · contradiction
#print axioms topBytes
#print axioms topSound
end Uniform2753.Wire
