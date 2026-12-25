import Alias29Wire
import Uniform2753Bridge

namespace Uniform2753.Wire
open Uniform2753.Bridge Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 50000

def ceilDiv (x y : ℕ) := (x+y-1)/y

def pathMods (a b : Bool) : List ℕ :=
  [256] ++ ([128,512,512,16,16].take (3+a.toNat+b.toNat)).reverse ++
  [16,16,32,64,128,256,512,124] ++
  [1] ++ ([78,512,256,128,54,32,16,16].take (8-a.toNat)).reverse ++
  [8,16,32,60,128,256,512,90] ++
  [1] ++ ([256,128,56,32,16,16].take (6-b.toNat)).reverse

def nodeRad (m : ℕ) := ceilDiv (131*2^16) m * 2^104
def carry (i w : ℕ) := ceilDiv (131*2^w) (newCT i)

def radices (a b : Bool) : List ℕ :=
  [2^92,135*2^121] ++ List.replicate 132 (131*2^121) ++
  [8,3,8,5,5,ceilDiv (131*2^101) (5*98791),
   carry 0 120,carry 1 119,carry 2 119,carry 3 120] ++
  (pathMods a b).map nodeRad

theorem layout (a b : Bool) :
    (pathMods a b).length = 36 ∧ (radices a b).length = 180 ∧
    (radices a b).prod = (radices false false).prod ∧
    256^2752 < (radices a b).prod ∧ (radices a b).prod ≤ 256^2753 := by
  cases a <;> cases b <;> decide +kernel

theorem callBudget :
    597 + (newV 0 + newV 1 + newV 2 + newV 3) - 2 = 2258 ∧
    2258 = 2753*4121/5024 := by decide +kernel

def pack (a b : Bool) (xs : List ℕ) := bytes 2753 (encode (radices a b) xs)
def unpack (a b : Bool) (bs : List (Fin 256)) : Option (List ℕ) :=
  if bs.length = 2753 then decodeChecked (radices a b) (readLE bs) else none

theorem roundtrip {a b : Bool} {xs : List ℕ} (h : valid (radices a b) xs = true) :
    (pack a b xs).length = 2753 ∧ unpack a b (pack a b xs) = some xs := by
  have v := encode_lt h
  have bound := v.trans_le (layout a b).2.2.2.2
  refine ⟨length_bytes _ _,?_⟩
  rw [unpack,pack,length_bytes,if_pos rfl,read_bytes _ _ bound,decodeChecked,if_pos v,decode_encode h]

theorem reverse {a b : Bool} {bs : List (Fin 256)} {xs : List ℕ}
    (h : unpack a b bs = some xs) :
    valid (radices a b) xs = true ∧ pack a b xs = bs := by
  unfold unpack at h
  split at h
  · rename_i len
    unfold decodeChecked at h
    split at h
    · rename_i v
      cases h
      exact ⟨valid_decode v,by rw [pack,encode_decode v,← len,Alias29.Wire.bytes_read]⟩
    · cases h
  · cases h
#print axioms layout
#print axioms roundtrip
#print axioms reverse
end Uniform2753.Wire
