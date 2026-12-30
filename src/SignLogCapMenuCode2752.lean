import SignLogCode2752
import SignMenuCode2752

/-! The capped signer log keeps the signer menu words 5994-6247 unchanged,
so every menu lemma stated over `MenuCode im` applies to it. -/

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxRecDepth 40000 in
theorem menu_words : (image.code.drop 5994).take 254 = Signer.menuWords := by decide

set_option maxRecDepth 20000 in
instance logMenu : Signer.MenuCode image :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) (by rw [Signer.menuWords_length]; exact menu_words)⟩

#print axioms logMenu

end Alias29.U2752.SignerLog
