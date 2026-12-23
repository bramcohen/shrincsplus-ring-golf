import Alias29ColumnInput
import Alias29ColumnSaltAddress
import Alias29TreeLowLimbs
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 3200
set_option exponentiation.threshold 10000

/-- UNTESTED. Words 1 and 2 of the secret-salt query are the low 128 bits of the key, for every
message: the key bytes at address 0 of the signing start state survive the message write at 48,
`lowLimbsAt` reads them as limbs, and `Startup.salt` places `getMem 0` and `getMem 8` there.
Both steps are proved for an abstract state `s`; the concrete `initialState` is only matched once,
as in `mData`. -/
theorem secretLow (sk : SecretKey) (m : Message) :
    unpackWord (secretAt sk m).2 1 = sk.extractLsb' 0 64 ∧
    unpackWord (secretAt sk m).2 2 = sk.extractLsb' 64 64 := by
  have hk : (bytes sk).length = 32 := by simp [bytes]
  have frame (s : MachineState) :
      At ((s.writeBytesAsWords 0 (bytes sk)).writeBytesAsWords 48 (bytes m)) 0 (bytes sk) := by
    have h0 : At (s.writeBytesAsWords 0 (bytes sk)) 0 (bytes sk) :=
      At.loaded s 0 (bytes sk) (by decide) (by rw [hk]; decide)
    intro i hi
    have hi32 : i < 32 := by rw [hk] at hi; exact hi
    have hm : ((s.writeBytesAsWords 0 (bytes sk)).writeBytesAsWords 48 (bytes m)).getMem
        (alignToDword (BitVec.ofNat 64 (0+i))) =
        (s.writeBytesAsWords 0 (bytes sk)).getMem (alignToDword (BitVec.ofNat 64 (0+i))) := by
      apply getMem_writeBytesAsWords_ne
      intro k hk2 he
      rw [show (48 : Word) = BitVec.ofNat 64 48 from rfl] at he
      simp only [bytes,List.length_map,List.length_range] at hk2
      have q := congrArg BitVec.toNat he
      rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0+i < 2^64 by omega),
        Nat.mod_eq_of_lt (show 48 < 2^64 by omega), Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),
        Nat.mod_eq_of_lt (show 48+8*k < 2^64 by omega)] at q
      omega
    refine Eq.trans ?_ (h0 i hi)
    unfold MachineState.getByte
    rw [hm]
  have gen (s : MachineState) (h : At s 0 (bytes sk)) :
      unpackWord (Startup.salt s).2 1 = sk.extractLsb' 0 64 ∧
      unpackWord (Startup.salt s).2 2 = sk.extractLsb' 64 64 := by
    have l := _root_.Alias29.Images.Tree.lowLimbsAt h
    refine ⟨?_,?_⟩
    · rw [Startup.salt,query_word _ _ _ (show 1 < 8 by omega)]
      exact l.1
    · rw [Startup.salt,query_word _ _ _ (show 2 < 8 by omega)]
      exact l.2
  have key : At (initialState candidate .sign (sk,m)) 0 (bytes sk) := by
    unfold initialState
    exact frame _
  exact gen _ key
#print axioms secretLow
end
end Short2755.Primary.RootGame.Alias29.External.Projection
