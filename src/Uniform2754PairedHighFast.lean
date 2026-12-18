import Uniform2754PairedHighTerminal
import Alias29PairedShareEq
namespace Alias29.PairLite.Tape.P2
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-- In a broad continuation only the flag and surviving count affect lookup. -/
def reducedGain (B : Rates) (f : ℕ) : Gain := fun o t s =>
  let g := if o then 2 else if f≠0 ∨ t=2 then 1 else 0
  guarded B true g s 0 0 0

theorem reducedEq (B : Rates) (f a x y : ℕ) :
    gain B true f a x y = reducedGain B f := by
  funext o t s
  simp only [gain,reducedGain,Bool.true_or,guarded,if_true]

def fastCharge (A : Cells) (u b : ℕ) (B : Rates) (w : Bool) (f k d : ℕ) :=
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

theorem fastEq (u b : ℕ) (B : Rates) (w : Bool) (f k d : ℕ) :
    fastCharge registered u b B w f k d = charge registered u b B w true f k 0 0 d 0 := by
  rw [← sharingEq registered registered_ok]
  simp only [sharing,canonEq,reducedEq,Nat.mul_zero,Nat.zero_add,fastCharge]

def fastBroad (u b q : ℕ) (B : Rates) (f k : ℕ) :=
  let n := q-k
  let R := 1+broadMass n 1 1
  bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * fastCharge registered u b B true f k d) n
theorem fastBroadEq (u b q : ℕ) (B : Rates) :
    fastBroad u b q B = broad registered u b q B := by
  funext f k
  simp only [fastBroad,broad,fastEq]
#print axioms fastBroadEq
end Alias29.PairLite.Tape.P2
