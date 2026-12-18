import Uniform2754ImagesKeptStep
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

theorem Sim.frames (n : ℕ) (a : Fin n → Answer) (j k : ℕ) (s : Live M) (t : Salt)
    (active : r.valid j s) (count : j + k = 26)
    (aligned : ∀ i : Fin n, a i = (h (msg (t+(i.val:Salt)) m)).toFin) :
    calls h (run (engine z) sk m n k s t) ≤ Bank.readFrames seed e u c f n a j s.journal := by
  induction n generalizing j k s t with
  | zero => rw [run,calls_pure]; exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => rw [run,calls_pure]; exact Nat.zero_le _
    | succ k =>
      have hd : a 0 = (h (msg t m)).toFin := by
        rw [aligned]
        change _ = (h (msg t m)).toFin
        have zz : (((0 : Fin (n+1)).val : ℕ) : Salt) = 0 := by
          exact Nat.cast_zero
        rw [zz,add_zero]
      have tl : ∀ i : Fin n, Fin.tail a i = (h (msg (t+1+(i.val:Salt)) m)).toFin := by
        intro i
        change a i.succ = _
        rw [aligned,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_comm (i.val:Salt) 1,add_assoc]
      rw [Bank.readFrames,if_pos (show j < 26 by omega),hd]
      apply r.step _ _ active (by omega)
      · exact ih _ _ _ _ _ active count tl
      · intro s' hs'
        exact ih _ _ _ _ _ hs' (by omega) tl
#print axioms Sim.frames

omit r
open Short2755.Primary.RootGame.Alias29.External.Projection (secretTag)
def tape (h : Hash) : Bank.Context := fun q => h q.val
def physical (h : Hash) : Input Bank.book := (tape h,fun _ => 0)
variable (h : Hash) (sk : SecretKey) (m : Message)
theorem packet (k : Wire.Packet) :
    Bank.rawSearch (tape h) k = h (physicalQuery k) := rfl
theorem offset :
    Bank.offset sk m (Bank.context (physical h)) = start (h (secretAt sk m)) := by
  have ht : Alias29.Shortage.qLow (Bank.saltSlot sk m).val = 2 := secretTag sk m
  have hp := Bank.visible (Or.inr ht)
  unfold Bank.offset Bank.prior Bank.context
  rw [if_neg (show ¬ Alias29.Shortage.qLow (Bank.saltSlot sk m).val = 3 by omega),if_pos hp]
  rfl
theorem sample (n : ℕ) (hn : n ≤ 2^64) (i : Fin n) :
    Bank.answers sk m n hn (Bank.context (physical h)) i =
      (h (msg (start (h (secretAt sk m)) + (i.val:Salt)) m)).toFin := by
  unfold Bank.answers
  rw [offset]
  let q := Bank.series m (start (h (secretAt sk m))) n hn i
  have hp := Bank.visible (q:=q.val.val) (Or.inl q.property)
  change (Bank.context (physical h) q.val).toFin = _
  unfold Bank.context
  rw [if_pos hp]
  rfl
#print axioms packet
#print axioms offset
#print axioms sample

end
end Alias29.U2754.Images.Kept

