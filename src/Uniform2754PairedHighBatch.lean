import Uniform2754PairedHighKernel
namespace Alias29.PairLite.Tape.P2Kernel
open FastRows
set_option maxHeartbeats 170000000
set_option maxRecDepth 66000
set_option exponentiation.threshold 700000
def sharedCharge (A : Cells) (u b : Nat) (B : Rates) (w : Bool) (f k d : Nat) :=
  let g := reducedGain B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital A u b k d w i
  if cap=0 then 0 else
  if cap * canon (k+d) (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := slab A u b k d w i * canon (k+d) (fun t => forward (365+20*t) (flat g) ((t+1)*6))
    roundUp (field s p (m-1)) (unit b (k+d))
  else slabPay A u b k d w i g 0


def sharedBroad (u b q : Nat) (B : Rates) (f k : Nat) :=
  let n := q-k
  let R := 1+broadMass n 1 1
  bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * sharedCharge registered u b B true f k d) n

theorem canonValue {α : Type} (n : Nat) (g : Nat → α) : canon n g = g n := by cases n <;> rfl
theorem sharedChargeEq (A : Cells) (u b : Nat) (B : Rates) (w : Bool) (f k d : Nat) :
    sharedCharge A u b B w f k d = fastCharge A u b B w f k d := by
  simp only [sharedCharge,fastCharge,canonValue,stride,nr] <;> rfl
theorem sharedBroadEq (u b q : Nat) (B : Rates) : sharedBroad u b q B = fastBroad u b q B := by
  funext f k
  simp only [sharedBroad,fastBroad,sharedChargeEq]
def segmentG := sharedBroad 16 10 73 (expand w11)
def runHit (g : Wide) (z lo n f : Nat) := (List.range n).all (fun i => decide (g f (lo+i) = read z f (lo+i)))
theorem at3f0 : runHit segmentG z10 3 3 0 = true := by decide +kernel
theorem at3f1 : runHit segmentG z10 3 3 1 = true := by decide +kernel
theorem at3f2 : runHit segmentG z10 3 3 2 = true := by decide +kernel
theorem at6f0 : runHit segmentG z10 6 3 0 = true := by decide +kernel
theorem at6f1 : runHit segmentG z10 6 3 1 = true := by decide +kernel
theorem at6f2 : runHit segmentG z10 6 3 2 = true := by decide +kernel
#print axioms at3f0
end Alias29.PairLite.Tape.P2Kernel
