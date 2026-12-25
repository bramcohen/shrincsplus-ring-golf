import Uniform2754ChainServiceNewSplit
namespace Uniform2753.Service
open Uniform2753.Wire Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 50000

def code (rs ls xs : List ℕ) : ℕ :=
  encode ls (lower ls xs) + ls.prod * encode (highs rs ls) (upper ls xs)

def readCode (rs ls : List ℕ) (k : ℕ) : Option (List ℕ) :=
  let hi := k / ls.prod
  let xs := merge ls (decode ls (k % ls.prod)) (decode (highs rs ls) hi)
  if hi < (highs rs ls).prod ∧ valid rs xs = true then some xs else none

theorem readWrite {rs ls xs : List ℕ} (len : ls.length = rs.length)
    (pos : ∀ l ∈ ls, 0 < l) (v : valid rs xs = true) :
    code rs ls xs < ls.prod * (highs rs ls).prod ∧ readCode rs ls (code rs ls xs) = some xs := by
  obtain ⟨lo,hi,m⟩ := splitValid len pos v
  have l := encode_lt lo
  have h := encode_lt hi
  have p := Nat.zero_lt_of_lt l
  constructor
  · have t := Nat.mul_le_mul_left ls.prod (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at t
    exact (Nat.add_lt_add_right l _).trans_le (by rw [Nat.add_comm];exact t)
  simp only [readCode,code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt l,zero_add,decode_encode lo,decode_encode hi,m]
  exact if_pos ⟨h,v⟩

theorem writeRead {rs ls xs : List ℕ} {k : ℕ} (len : ls.length = rs.length)
    (p : 0 < ls.prod) (v : readCode rs ls k = some xs) :
    valid rs xs = true ∧ code rs ls xs = k := by
  unfold readCode at v
  dsimp only at v
  split at v
  · rename_i e
    cases v
    have l := Nat.mod_lt k p
    have a : (decode (highs rs ls) (k/ls.prod)).length = ls.length := by
      simp [highs,len]
    obtain ⟨lo,hi⟩ := unsplit (valid_decode l) a
    refine ⟨e.2,?_⟩
    rw [code,lo,hi,encode_decode l,encode_decode e.1,Nat.mod_add_div]
  contradiction

def emit (a b : Bool) (xs : List ℕ) := bytes 2753 (code (radices a b) lows xs)
def parse (a b : Bool) (bs : List (Fin 256)) :=
  if bs.length = 2753 then readCode (radices a b) lows (readLE bs) else none

theorem complete {a b : Bool} {xs : List ℕ} (v : valid (radices a b) xs = true) :
    (emit a b xs).length = 2753 ∧ parse a b (emit a b xs) = some xs := by
  obtain ⟨len,pos,low,hi,_⟩ := geometry a b
  obtain ⟨bound,eq⟩ := readWrite len pos v
  have fit := bound.trans_le (Nat.mul_le_mul_left _ hi)
  rw [low,← pow_add] at fit
  refine ⟨length_bytes _ _,?_⟩
  rw [parse,emit,length_bytes,if_pos rfl,read_bytes _ _ fit]
  exact eq

theorem sound {a b : Bool} {xs : List ℕ} {bs : List (Fin 256)}
    (ok : parse a b bs = some xs) :
    valid (radices a b) xs = true ∧ emit a b xs = bs := by
  obtain ⟨len,_,low,_⟩ := geometry a b
  unfold parse at ok
  split at ok
  · rename_i sz
    have p : 0 < lows.prod := by rw [low]; positivity
    obtain ⟨v,eq⟩ := writeRead len p ok
    exact ⟨v,by rw [emit,eq,←sz,Alias29.Wire.bytes_read]⟩
  contradiction

theorem conversion {a b : Bool} {xs : List ℕ} {bs : List (Fin 256)}
    (ok : parse a b bs = some xs) :
    unpack a b (pack a b xs) = some xs ∧ emit a b xs = bs :=
  ⟨(roundtrip (sound ok).1).2,(sound ok).2⟩
#print axioms complete
#print axioms sound
#print axioms conversion
end Uniform2753.Service
