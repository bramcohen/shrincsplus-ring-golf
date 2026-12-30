import Uniform2754PairedLowSixRow2752
import Uniform2754PairedLowDigitCore2752
import Uniform2754PairedLowCompactEq
namespace Alias29.PairLite.Tape.P1
theorem slimRowEq (s : Nat) (G : Gain) (j : Nat) :
    Slim.row6 s G j = row6 s G j := rfl

theorem slimSixEq (s : Nat) (G : Gain) (j : Nat) :
    Slim.six s G j = six s G j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Slim.six, six, ih, slimRowEq]

theorem slimDigitEq (C : Columns) :
    Slim.coherentCheck C = coherentCheck C := rfl

theorem slimCoherent {C : Columns} (h : Slim.coherentCheck C = true) :
    Compact.Coherent C :=
  Compact.coherentOfCheck ((slimDigitEq C).symm.trans h)

#print axioms slimRowEq
#print axioms slimSixEq
#print axioms slimDigitEq
#print axioms slimCoherent
end Alias29.PairLite.Tape.P1
