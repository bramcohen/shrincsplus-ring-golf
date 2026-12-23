import SignInitialZero
import Alias29StartAfter

/-! UNTESTED. The two scratch predicates of the sign start state, `blank` (addresses 65536 up to
262144) and `clear` (393216 up to 423680), hold for the standard sign layout, key at 0 and message
at 48, whenever `dataBase` is at least 423680. Both ranges lie between the rounded input end 80 and
`dataBase`, so they follow from `initialState_sign_getMem_zero`. -/

namespace Alias29.Images.Startup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem initialState_sign_blank (submission : Submission)
    (input : ShrincsGolf.Input submission.sizes .sign)
    (hk : submission.layout.secretKey = 0) (hm : submission.layout.message = 48)
    (hdb : 423680 ≤ Riscv.dataBase (submission.image .sign))
    (hdata : Riscv.dataBase (submission.image .sign) +
      (submission.image .sign).data.length + 8 < 2 ^ 64) :
    blank (initialState submission .sign input) := by
  intro a h1 h2
  exact initialState_sign_getMem_zero submission input a hk hm (by omega) (by omega) hdata

theorem initialState_sign_clear (submission : Submission)
    (input : ShrincsGolf.Input submission.sizes .sign)
    (hk : submission.layout.secretKey = 0) (hm : submission.layout.message = 48)
    (hdb : 423680 ≤ Riscv.dataBase (submission.image .sign))
    (hdata : Riscv.dataBase (submission.image .sign) +
      (submission.image .sign).data.length + 8 < 2 ^ 64) :
    clear (initialState submission .sign input) := by
  intro a h1 h2
  exact initialState_sign_getMem_zero submission input a hk hm (by omega) (by omega) hdata

#print axioms initialState_sign_blank
end Alias29.Images.Startup
