import Uniform2754PairedHighKernel
import ShrinkHighWords2752
namespace Alias29.PairLite.Tape.P2Kernel.TrialKernel
open FastRows
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 700000
abbrev Wide := Nat → Nat → Nat
def expand (F : Wide) : Rates := fun _ f k _ _ _ => F f k
def compress (B : Rates) : Wide := fun f k => B true f k 0 0 0
def read (z f k : Nat) := (z >>> (208 * (3*k + f))) % 2^208

def cached (g : Wide) (z : Nat) : Wide := fun f k =>
  if f<3 ∧ k<74 then read z f k else g f k


def g11 := compress (memo (fastFinish 73))
def z11 : Nat := eval% ShrinkHighWords2752.build 73 g11

def w11 := cached g11 z11

def reducedGain (B : Rates) (f : Nat) : Gain := fun o t s =>
  let g := if o then 2 else if f≠0 ∨ t=2 then 1 else 0
  guarded B true g s 0 0 0


def fastCharge (A : Cells) (u b : Nat) (B : Rates) (w : Bool) (f k d : Nat) :=
  let g := reducedGain B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital A u b k d w i
  if cap=0 then 0 else
  if cap * acc (flat g) m < 2^s then
    let p := slab A u b k d w i * forward s (flat g) m
    roundUp (field s p (m-1)) (unit b (k+d))
  else slabPay A u b k d w i g 0


def fastBroad (u b q : Nat) (B : Rates) (f k : Nat) :=
  let n := q-k
  let R := 1+broadMass n 1 1
  bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * fastCharge registered u b B true f k d) n

def g10 := fastBroad 16 10 73 (expand w11)
def z10 : Nat := eval% ShrinkHighWords2752.build 73 g10
end Alias29.PairLite.Tape.P2Kernel.TrialKernel
namespace Alias29.PairLite.Tape.P2Kernel
theorem matchKernelWords :
    [TrialKernel.z11, TrialKernel.z10] =
    [z11, z10] := rfl
#print axioms matchKernelWords
end Alias29.PairLite.Tape.P2Kernel
