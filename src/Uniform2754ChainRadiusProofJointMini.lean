namespace RadiusMini
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000
def radix := 2^128
def limb (R x i : Nat) := x / R^i % R
end RadiusMini
