import Uniform2754ImagesStream
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage (qLow)
open Short2755.Primary.RootGame.Alias29.External.Projection
open Alias29.Images ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable section
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (sk : SecretKey) (m : Message) (n : ℕ) (hn : n ≤ 2^64)
theorem readSalt (x : Input book) :
    prior (context x) (saltSlot sk m) = x.1 (saltSlot sk m) := by
  have e : qLow (saltSlot sk m).val = 2 := secretTag sk m
  unfold prior context
  rw [if_neg (by omega : qLow (saltSlot sk m).val ≠ 3),if_pos (visible (Or.inr e))]

theorem streamIndex (x : Input book) (i : Fin n) :
    (series m (offset sk m (context x)) n hn i).val.val =
    Startup.stream (initialState candidate .sign (sk,m)) (x.1 (saltSlot sk m))
      (BitVec.ofNat 64 i.val) := by
  rw [stream,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (i.isLt.trans_le hn)]
  unfold offset
  rw [readSalt]
  rfl

theorem answerAt (x : Input book) (i : Fin n) :
    answers sk m n hn (context x) i =
    (x.1 (series m (offset sk m (context x)) n hn i).val).toFin := by
  let j := series m (offset sk m (context x)) n hn i
  have a : publicInput j.val.val := visible (Or.inl j.property)
  exact congrArg BitVec.toFin (show context x j.val = x.1 j.val from if_pos a)
#print axioms streamIndex
#print axioms answerAt
end
end Alias29.U2754.Images.Bank
