import Alias29StartBase
import SignImage2752
import PaidSignPaths

/-! The signer menu occupies code words 5994-6247 (0x6da8 to 0x71a0).
Any image holding these words runs the menu exactly as the signer does. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

/-- The signer's 254 menu words, from 0x6da8. -/
def menuWords : List (BitVec 32) := (image.code.drop 5994).take 254

/-- An image whose code holds the signer menu at 0x6da8. -/
class MenuCode (im : Image) : Prop where
  code : CodeAt im 0x6da8 menuWords

set_option maxRecDepth 20000 in
/-- Undetermined images default to the signer's, so existing call sites stay unchanged. -/
@[default_instance] instance signerMenu : MenuCode image := ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

set_option maxRecDepth 20000 in
theorem menuWords_length : menuWords.length = 254 := by decide

/-- A piece of the menu, k words in. -/
theorem MenuCode.piece {im : Image} [h : MenuCode im] (k : Nat) (xs : List (BitVec 32))
    (p : Word) (at_ : p = 0x6da8#64 + BitVec.ofNat 64 (4*k))
    (fits : k + xs.length ≤ 254) (eq : (menuWords.drop k).take xs.length = xs) :
    CodeAt im p xs := by
  have := CodeAt.sub h.code k xs.length (by rw [menuWords_length]; exact fits)
  rw [eq] at this
  rw [at_]; exact this

/-- An exact menu run: ordinary steps and one-query HASH calls, ending at the
named state. Unlike `PaidSign.Piece` it has no closed (halted or faulted) ending,
so it certifies that the end state is reached. -/
inductive MenuRun (im : Image) (q : Hash) : MachineState → MachineState → Nat → Prop where
  | refl {s} : MenuRun im q s s 0
  | steps {s t u k c b} (run : Steps im s k c t) (rest : MenuRun im q t u b) : MenuRun im q s u b
  | hash {s u b} (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true) (rest : MenuRun im q (writeHash s (q (hashInput s))) u b) :
      MenuRun im q s u ((hashInput s).blocks + b)
  | weaken {s u b B} (run : MenuRun im q s u b) (le : b ≤ B) : MenuRun im q s u B

namespace MenuRun
variable {im : Image} {q : Hash} {s t u : MachineState} {a b : Nat}

theorem trans (x : MenuRun im q s t a) (y : MenuRun im q t u b) : MenuRun im q s u (a+b) := by
  induction x with
  | refl => simpa using y
  | steps run _ ih => exact .steps run (ih y)
  | hash op mode valid _ ih => rw [Nat.add_assoc]; exact .hash op mode valid (ih y)
  | weaken _ le ih => exact .weaken (ih y) (by omega)

/-- Followed by a paid piece, an exact run is a paid piece. -/
theorem bind {post : MachineState → Prop} (x : MenuRun im q s t a)
    (y : PaidSign.Piece im q post t b) : PaidSign.Piece im q post s (a+b) := by
  induction x with
  | refl => simpa using y
  | steps run _ ih =>
    obtain ⟨o, seg⟩ := ih y
    exact ⟨_, .steps run seg⟩
  | hash op mode valid _ ih =>
    obtain ⟨o, seg⟩ := ih y
    rw [Nat.add_assoc]
    exact ⟨_, .hash op mode valid seg⟩
  | weaken _ le ih =>
    obtain ⟨o, seg⟩ := ih y
    exact ⟨_, seg.weaken (by omega) le_rfl⟩

theorem piece (x : MenuRun im q s t a) : PaidSign.Piece im q (Eq t) s a := by
  simpa using x.bind (b := 0) ⟨0, .next rfl⟩

end MenuRun

end Alias29.U2752.Signer
