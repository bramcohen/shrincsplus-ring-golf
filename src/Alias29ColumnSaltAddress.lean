import Alias29ColumnStream
import Alias29ColumnCleanTags
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2600
set_option exponentiation.threshold 10000

open _root_.Alias29.Shortage
def secretAt (sk : SecretKey) (m : Message) :=
  Startup.salt (initialState candidate .sign (sk,m))

theorem secretTag (sk : SecretKey) (m : Message) : qLow (secretAt sk m) = 2 := by
  rw [secretAt,Startup.salt,qLow_one]
  rfl

theorem secretWord (sk : SecretKey) (m : Message) (k : Nat) (hk : k < 4) :
    unpackWord (secretAt sk m).2 (k+3) = m.extractLsb' (64*k) 64 := by
  rw [secretAt,Startup.salt,query_word _ _ _ (show k+3 < 8 by omega)]
  refine Eq.trans ?_ (limb (mData sk m) k hk)
  interval_cases k <;> rfl

theorem secretInj (sk : SecretKey) : Function.Injective (secretAt sk) := by
  intro a b e
  have part (k : Nat) (hk : k < 4) : a.extractLsb' (64*k) 64 = b.extractLsb' (64*k) 64 := by
    rw [←secretWord sk a k hk,e,secretWord sk b k hk]
  have u := congrArg BitVec.toNat (part 0 (by decide))
  have v := congrArg BitVec.toNat (part 1 (by decide))
  have w := congrArg BitVec.toNat (part 2 (by decide))
  have x := congrArg BitVec.toNat (part 3 (by decide))
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at u v w x
  have p := a.isLt
  have q := b.isLt
  apply BitVec.eq_of_toNat_eq
  omega
theorem secretFrame (sk : SecretKey) (m : Message) : frame (secretAt sk m) = none :=
  Replay.plain (by rw [secretTag]; decide)
#print axioms secretInj
#print axioms secretFrame
end
end Short2755.Primary.RootGame.Alias29.External.Projection
