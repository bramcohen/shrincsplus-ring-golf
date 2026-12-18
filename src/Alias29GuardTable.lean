import Alias29ContactsSerial
import Alias29Decode
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open _root_.Alias29.Alphabet Finset
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
def skip (i : Key) := total fun j => if j < i then weight j else 0
theorem skipEq (i : Key) : skip i = offset i := by
  rw [skip,← sumTotal,offset,lower,sum_filter]
def rightWord (i : Key) (x : ℕ) :=
  digit x 0 = first i ∧ digit x 1 = second i ∧ x/256 = third i
theorem guardTable : ∀ i : Key, ∀ j < weight i,
    rightWord i (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.guard (skip i + j)) := by
  unfold rightWord
  decide +kernel
theorem correctWord (x : Fin 255) :
    rightWord (rankEquiv.symm x).1 (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.guard x.val) := by
  let a := rankEquiv.symm x
  have e : offset a.1 + a.2.val = x.val := congrArg Fin.val (rankEquiv.apply_symm_apply x)
  have h := guardTable a.1 _ a.2.isLt
  rw [skipEq,e] at h
  exact h
#print axioms correctWord
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
