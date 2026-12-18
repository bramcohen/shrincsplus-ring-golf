import Uniform2754ImagesKeptMachine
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

variable {M : Type} {z : Body M} {sk : SecretKey} {m : Message} {h : Hash}
   {seed : BitVec 128} {e : Bank.Context} {u : Bank.Setup} {c : Bank.Context}
   {f : Fixed.Forest} (r : Sim z sk h seed e u c f)
include r

theorem Sim.step {j k n : ℕ} {s : Live M} {t : Salt} (stay : ℕ) (next : State Unit → ℕ)
    (active : r.valid j s) (count : j + k = 25)
    (skip : calls h (run (engine z) sk m n (k+1) s (t+1)) ≤ stay)
    (retry : ∀ s', r.valid (j+1) s' →
      calls h (run (engine z) sk m n k s' (t+1)) ≤ next s'.journal) :
    calls h (run (engine z) sk m (n+1) (k+1) s t) ≤
    1 + Bank.stepReads seed e u c f s.journal j stay next (h (msg t m)).toFin := by
  rw [run_cost]
  apply Nat.add_le_add_left
  have d : 25-k = j := by omega
  cases p : pick u.mark (h (msg t m)).toFin with
  | none =>
    simpa only [engine,enter,d,r.mark _ _ active,p,calls_pure,evalWithAnswerFn_pure,
      Nat.zero_add,follow,Bank.stepReads] using skip
  | some i =>
    by_cases b : blocked (s.journal.past j) i
    · simpa only [engine,enter,d,r.mark _ _ active,p,if_pos b,calls_pure,
        evalWithAnswerFn_pure,Nat.zero_add,follow,Bank.stepReads] using skip
    obtain ⟨cost,out⟩ := r.attempt _ _ _ i active (by omega) p b
    simp only [engine,enter,d,r.mark _ _ active,p,if_neg b,calls_bind,evalWithAnswerFn_bind,
      calls_pure,evalWithAnswerFn_pure,Nat.add_zero,Bank.stepReads]
    apply Nat.add_le_add cost
    cases y : evalWithAnswerFn h (z.attempt sk s (h (msg t m)).toFin i) with
    | inl v =>
      rw [y] at out
      exact Nat.zero_le _
    | inr v =>
      rw [y] at out
      rw [out.1]
      exact retry _ out.2
#print axioms Sim.step

end
end Alias29.U2754.Images.Kept

