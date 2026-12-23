import Alias29ColumnSaltLow
import Alias29ColumnHiddenSeed
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open _root_.Alias29.Images ShrincsGolf
noncomputable section
set_option maxHeartbeats 300000

/-- UNTESTED. Equal secret-salt queries, for any two messages, have equal hidden low halves:
words 1 and 2 of the query are the two low key limbs (`secretLow`), and `Hidden.low` is the key
modulo 2^128. Same limb argument as `secretInj`, with two limbs instead of four. -/
theorem secretLow_hidden (sk sk2 : SecretKey) (m m2 : Message)
    (e : secretAt sk m = secretAt sk2 m2) : Hidden.low sk = Hidden.low sk2 := by
  have h1 := (secretLow sk m).1
  have h2 := (secretLow sk m).2
  have g1 := (secretLow sk2 m2).1
  have g2 := (secretLow sk2 m2).2
  rw [e] at h1 h2
  have u := congrArg BitVec.toNat (h1.symm.trans g1)
  have v := congrArg BitVec.toNat (h2.symm.trans g2)
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at u v
  have p := sk.isLt
  have q := sk2.isLt
  apply BitVec.eq_of_toNat_eq
  rw [Hidden.low,Hidden.low,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
#print axioms secretLow_hidden
end
end Short2755.Primary.RootGame.Alias29.External.Projection
