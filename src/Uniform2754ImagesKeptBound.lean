import Uniform2754ImagesKeptFrames
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Uniform2754.Calls
open Uniform2754.Calls.Hypertree (State)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (Stage Mark pick blocked)
open scoped Classical
attribute [local irreducible] Bank.book
set_option synthInstance.maxSize 35000

open Alias29.Images.Tree (seed128)
open Uniform2754.Calls.Hypertree (topCalls)
variable {M : Type} (z : Body M) (sk : SecretKey) (m : Message) (h : Hash)
def env := Bank.prior (Bank.context (physical h))
def model := Bank.fixedBuild (Bank.starts (seed128 sk)) (env h) (Bank.topOf sk (tape h))
def trees := (Bank.fields (seed128 sk) (physical h)).2.2
abbrev Realization := Sim z sk h (seed128 sk) (env h) (model sk h) (tape h) (trees sk h)
structure Ready where
  toRealization : Realization z sk h
  cost : calls h (z.prepare sk) ≤ topCalls (Bank.topOf sk (tape h))
  beginRun : ∀ s, evalWithAnswerFn h (z.prepare sk) = some s →
    toRealization.valid 0 s ∧ s.journal = Bank.start (env h) (Bank.topOf sk (tape h))

theorem sign_bound (r : Ready z sk h) :
    calls h (programs (engine z) .sign (sk,m)) ≤ Bank.readCount sk m (tape h) := by
  let a := Bank.answers sk m (2^26) (by decide) (Bank.context (physical h))
  let J := Bank.start (env h) (Bank.topOf sk (tape h))
  let D := Bank.readFrames (seed128 sk) (env h) (model sk h) (tape h) (trees sk h) (2^26) a 0 J
  change _ ≤ topCalls (Bank.topOf sk (tape h)) + 1 + D
  rw [Nat.add_comm (topCalls _), Nat.add_assoc]
  cases hs : evalWithAnswerFn h (z.prepare sk) with
  | none =>
    change calls h (sign (engine z) sk m) ≤ _
    simp only [sign,calls_bind,calls_hQuery,engine,hs,calls_pure,Nat.add_zero]
    exact Nat.add_le_add_left (le_trans r.cost (Nat.le_add_right _ _)) _
  | some s =>
    rw [work _ _ _ _ _ hs]
    apply Nat.add_le_add_left
    apply Nat.add_le_add r.cost
    obtain ⟨active,init⟩ := r.beginRun s hs
    have b := Sim.frames r.toRealization (m:=m) (2^26) a 0 26 s (start (h (secretAt sk m)))
      active rfl (sample h sk m _ _)
    rw [init] at b
    exact b
#print axioms sign_bound

end
end Alias29.U2754.Images.Kept

