import Uniform2754ImagesSearchFrames
import Uniform2754ImagesCompleteCount
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Uniform2754.Calls.Hypertree (topCalls)
open Alias29.Images.Tree (seed128)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (sk : SecretKey) (m : Message)

def readCount (c : Context) :=
  let key := seed128 sk
  let y : Input book := (c,fun _ => 0)
  let e := prior (context y)
  let w := fields key y
  let f := answers sk m (2^26) (by decide) (context y)
  let u := fixedBuild (starts key) e w.2.1
  topCalls w.2.1 + 1 + readFrames key e u c w.2.2 (2^26) f 0 (start e w.2.1)

theorem readCountBound (c : Context) : readCount sk m c ≤ count sk m c := by
  let key := seed128 sk
  let y : Input book := (c,fun _ => 0)
  let e := prior (context y)
  let w := fields key y
  let f := answers sk m (2^26) (by decide) (context y)
  let u := fixedBuild (starts key) e w.2.1
  exact Nat.add_le_add_left (framesBound key e u c w.2.2 (blank e) (2^26) f 0 (start e w.2.1))
    (topCalls w.2.1 + 1)

theorem readMoment : (𝔼 c,R ^ readCount sk m c) < (2:ℝ)^16 :=
  lt_of_le_of_lt (ex_le_ex (fun c => pow_le_pow_right₀ rate_one (readCountBound sk m c)))
    (moment sk m)
#print axioms readCountBound
#print axioms readMoment
end
end Alias29.U2754.Images.Bank
