import Uniform2754ChainWarmProofMiniLate
namespace WarmMini.Tail.Card22x3
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000

def pad (big ordinary : Bool) (n : Nat) :=
  if !ordinary && n==0 then 12 else if big then 158 else 104
def v4 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 66560 (k*768) + 768*B + (max 68608 (k*1024) + 1024*B)*B^(L+1)
def dx4 (L B : Nat) (big regular : Bool) : Row := row 0x0 4 (v4 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev) noMore fixed
def v12 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 33792 (k*384) + 384*B + (max 71680 (k*1024) + 1024*B)*B^(L+1)
def dx12 (L B : Nat) (big regular : Bool) : Row := row 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000000 12 (v12 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev) (dx4 L B big regular) fixed
def v28 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 17408 (k*192) + 192*B + (max 69632 (k*768) + 768*B)*B^(L+1)
def dx28 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaa9555aaaaaaa9a555555555554000000000000000 28 (v28 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev + draw 28 k (v28 L B big regular n) prev) (dx12 L B big regular) fixed
def v60 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 9216 (k*96) + 96*B + (max 36864 (k*384) + 384*B)*B^(L+1)
def dx60 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaa955555aaaaaaaaaaaaaaaaaaaaaa80000000000000000000 60 (v60 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev + draw 28 k (v28 L B big regular n) prev + draw 60 k (v60 L B big regular n) prev) (dx28 L B big regular) fixed
def v124 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 5120 (k*48) + 48*B + (max 20480 (k*192) + 192*B)*B^(L+1)
def dx124 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000000000000000 124 (v124 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev + draw 28 k (v28 L B big regular n) prev + draw 60 k (v60 L B big regular n) prev + draw 124 k (v124 L B big regular n) prev) (dx60 L B big regular) fixed
def v252 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 3072 (k*24) + 24*B + (max 4096 (k*64) + 64*B)*B^(L+1)
def dx252 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000000000 252 (v252 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev + draw 28 k (v28 L B big regular n) prev + draw 60 k (v60 L B big regular n) prev + draw 124 k (v124 L B big regular n) prev + draw 252 k (v252 L B big regular n) prev) (dx124 L B big regular) fixed
def v508 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 1024 (k*4) + 4*B + (max 0 (k*0) + 0*B)*B^(L+1)
def dx508 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000 508 (v508 L B big regular) (fun n prev k => draw 4 k (v4 L B big regular n) prev + draw 12 k (v12 L B big regular n) prev + draw 28 k (v28 L B big regular n) prev + draw 60 k (v60 L B big regular n) prev + draw 124 k (v124 L B big regular n) prev + draw 252 k (v252 L B big regular n) prev + draw 508 k (v508 L B big regular n) prev) (dx252 L B big regular) fixed
def pay (L B : Nat) (big regular : Bool) (n : Nat) := dx508 L B big regular n 160
theorem bounded : ∀ big regular : Bool, ∀ n : Fin 15,
    pay 14 1 big regular n.val < 2^928 := by decide +kernel
#print axioms bounded
