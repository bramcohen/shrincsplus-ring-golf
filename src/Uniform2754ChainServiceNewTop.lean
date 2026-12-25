import Uniform2754ChainServiceNewBytes

/- The four implicit digits belong to the preselected top quotient.
   No lower search needs to know a nonce-dependent sibling in advance. -/
namespace Uniform2753.Service.Top
open Uniform2753.Wire Uniform2753.Bridge Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 50000

def bases := [newCT 0,newCT 1,newCT 2,newCT 3]
def limit := ceilDiv (131*2^101) (5*98791)
def remaining := ceilDiv limit bases.prod
theorem sizes :
    bases.prod = 9094895598557475000 ∧ 0 < bases.prod ∧ bases.prod < 2^63 ∧
    remaining = 73929157 ∧ remaining * bases.prod < 2^90 := by decide +kernel

def targets (q : ℕ) := decode bases q
def restore (t : List ℕ) (u : ℕ) := encode bases t + bases.prod * u

private theorem splitAux (rs : List ℕ) (p : 0 < rs.prod) (q : ℕ) :
    valid rs (decode rs q) = true ∧ encode rs (decode rs q) + rs.prod * (q/rs.prod) = q := by
  induction rs generalizing q with
  | nil => simp [valid,decode]
  | cons r rs ih =>
    rw [List.prod_cons] at p
    have hr := Nat.pos_of_mul_pos_right p
    have h := Nat.pos_of_mul_pos_left p
    obtain ⟨v,e⟩ := ih h (q/r)
    rw [decode_cons,encode_cons,List.prod_cons,← Nat.div_div_eq_div_mul]
    refine ⟨valid_cons.mpr ⟨Nat.mod_lt _ hr,v⟩,?_⟩
    rw [Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add,e,Nat.mod_add_div]

theorem extract {q : ℕ} (h : q < limit) :
    valid bases (targets q) = true ∧ q/bases.prod < remaining ∧
      restore (targets q) (q/bases.prod) = q := by
  have p := sizes.2.1
  have e := splitAux bases p q
  exact ⟨e.1,(Nat.div_lt_iff_lt_mul p).mpr (h.trans_le (ceil_bound _ _ p)),e.2⟩

theorem unique {ts : List ℕ} {u : ℕ} (v : valid bases ts = true) :
    targets (restore ts u) = ts ∧ restore ts u / bases.prod = u := by
  let q := restore ts u
  have p := sizes.2.1
  have d : q / bases.prod = u := by
    unfold q restore
    rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (encode_lt v),zero_add]
  refine ⟨?_,d⟩
  have e := splitAux bases p q
  have z := e.2
  rw [d] at z
  have eq : encode bases (targets q) = encode bases ts := Nat.add_right_cancel z
  exact (decode_encode e.1).symm.trans ((congrArg (decode bases) eq).trans (decode_encode v))

def rad (a b : Bool) : List ℕ :=
  [2^92,135*2^121] ++ List.replicate 132 (131*2^121) ++
  [8,3,8,5,5,remaining,131*2^120,131*2^119,131*2^119,131*2^120] ++
  (pathMods a b).map nodeRad

def ls : List ℕ :=
  [2^92] ++ List.replicate 132 (2^121) ++ [2^120] ++
  List.replicate 5 1 ++ [1] ++ List.replicate 4 (2^116) ++ List.replicate 36 (2^104)

theorem fits (a b : Bool) :
    ls.length = (rad a b).length ∧ (∀ l ∈ ls, 0 < l) ∧ ls.prod = 256^2549 ∧
    (highs (rad a b) ls).prod ≤ 256^204 ∧
    (rad a b).length = 180 ∧ (∀ h ∈ highs (rad a b) ls, 0 < h ∧ h < 2^27) := by
  cases a <;> cases b <;> decide +kernel

def write (a b : Bool) (xs : List ℕ) := bytes 2753 (code (rad a b) ls xs)
def read (a b : Bool) (bs : List (Fin 256)) :=
  if bs.length = 2753 then readCode (rad a b) ls (readLE bs) else none

theorem round {a b : Bool} {xs : List ℕ} (v : valid (rad a b) xs = true) :
    (write a b xs).length = 2753 ∧ read a b (write a b xs) = some xs := by
  obtain ⟨len,pos,low,hi,_⟩ := fits a b
  obtain ⟨bound,eq⟩ := readWrite len pos v
  have fit := bound.trans_le (Nat.mul_le_mul_left _ hi)
  rw [low,← pow_add] at fit
  refine ⟨length_bytes _ _,?_⟩
  rw [read,write,length_bytes,if_pos rfl,read_bytes _ _ fit]
  exact eq

theorem inverse {a b : Bool} {xs : List ℕ} {bs : List (Fin 256)}
    (ok : read a b bs = some xs) :
    valid (rad a b) xs = true ∧ write a b xs = bs := by
  obtain ⟨len,_,low,_⟩ := fits a b
  unfold read at ok
  split at ok
  · rename_i sz
    have p : 0 < ls.prod := by rw [low]; positivity
    obtain ⟨v,eq⟩ := writeRead len p ok
    exact ⟨v,by rw [write,eq,←sz,Alias29.Wire.bytes_read]⟩
  contradiction
#print axioms extract
#print axioms unique
#print axioms fits
#print axioms round
#print axioms inverse
end Uniform2753.Service.Top
