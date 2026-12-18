namespace AgeWords
set_option maxHeartbeats 45000000
set_option maxRecDepth 35000

def slot (q bits early late V : Nat) :=
  V + (V * early <<< bits) + (V * late <<< (bits*(q+1)))

def sample (V z t : Nat) :=
  ((V >>> (384*z)) >>> (192*t)) % (2^192)

def foldAge (q bits unit extra V : Nat) : Nat → Nat
  | 0 => sample V 0 0
  | n+1 =>
    let F := foldAge q bits unit extra V n
    let a := slot q bits unit unit 1
    let x := sample V (n+1) 0
    let y := sample V (n+1) 1
    slot q bits extra extra F + a^n *
      (slot q bits unit unit x + slot q bits (2*unit) unit y)

def packed (q bits unit extra old middle tag V : Nat) :=
  let z := foldAge q bits unit extra V old
  let m := min middle tag
  z * slot q bits 0 unit 1 ^ (middle-m) * slot q bits 0 (2*unit) 1 ^ m

def read (bits r P : Nat) := (P >>> (bits*r)) % (2^bits)
end AgeWords
