import Uniform2754ChainWarmProofMiniLate
namespace WarmMini.Tail.Card22x1
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000

def pad (big ordinary : Bool) (n : Nat) :=
  if !ordinary && n==0 then 12 else if big then 158 else 104
def v2 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 132096 (k*512) + 512*B + (max 268288 (k*1536) + 1536*B)*B^(L+1)
def dx2 (L B : Nat) (big regular : Bool) : Row := row 0x0 2 (v2 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev) noMore fixed
def v6 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 66560 (k*256) + 256*B + (max 266240 (k*1024) + 1024*B)*B^(L+1)
def dx6 (L B : Nat) (big regular : Bool) : Row := row 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555500000 6 (v6 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev) (dx2 L B big regular) fixed
def v14 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 33792 (k*128) + 128*B + (max 135168 (k*512) + 512*B)*B^(L+1)
def dx14 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaa5aaaa9956aa95555aa55555555555555000000000 14 (v14 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev) (dx6 L B big regular) fixed
def v30 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 17408 (k*64) + 64*B + (max 69632 (k*256) + 256*B)*B^(L+1)
def dx30 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaaaa95556aaaaaaaaa000000000000 30 (v30 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev + draw 30 k (v30 L B big regular n) prev) (dx14 L B big regular) fixed
def v62 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 9216 (k*32) + 32*B + (max 28672 (k*64) + 64*B)*B^(L+1)
def dx62 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000000 62 (v62 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev + draw 30 k (v30 L B big regular n) prev + draw 62 k (v62 L B big regular n) prev) (dx30 L B big regular) fixed
def v126 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 5120 (k*16) + 16*B + (max 0 (k*0) + 0*B)*B^(L+1)
def dx126 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000 126 (v126 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev + draw 30 k (v30 L B big regular n) prev + draw 62 k (v62 L B big regular n) prev + draw 126 k (v126 L B big regular n) prev) (dx62 L B big regular) fixed
def v254 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 3072 (k*8) + 8*B + (max 0 (k*0) + 0*B)*B^(L+1)
def dx254 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000 254 (v254 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev + draw 30 k (v30 L B big regular n) prev + draw 62 k (v62 L B big regular n) prev + draw 126 k (v126 L B big regular n) prev + draw 254 k (v254 L B big regular n) prev) (dx126 L B big regular) fixed
def v510 (L B : Nat) (big regular : Bool) (n : Nat) :=
  let k := pad big regular n
  max 1024 (k*2) + 2*B + (max 0 (k*0) + 0*B)*B^(L+1)
def dx510 (L B : Nat) (big regular : Bool) : Row := row 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000 510 (v510 L B big regular) (fun n prev k => draw 2 k (v2 L B big regular n) prev + draw 6 k (v6 L B big regular n) prev + draw 14 k (v14 L B big regular n) prev + draw 30 k (v30 L B big regular n) prev + draw 62 k (v62 L B big regular n) prev + draw 126 k (v126 L B big regular n) prev + draw 254 k (v254 L B big regular n) prev + draw 510 k (v510 L B big regular n) prev) (dx254 L B big regular) fixed
def pay (L B : Nat) (big regular : Bool) (n : Nat) := dx510 L B big regular n 413
theorem bounded : ∀ big regular : Bool, ∀ n : Fin 15,
    pay 14 1 big regular n.val < 2^928 := by decide +kernel
#print axioms bounded
