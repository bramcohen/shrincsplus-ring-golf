import SignInitialScratch
import SignInitialData
import Alias29SignData
import DataBaseFit

/-! UNTESTED. `Alias29StartAfter.Valid` for the initial sign state of any submission whose layout is
the standard one (key at 0, message at 48), whose image is valid and under the size limit, and whose
`dataBase` is 16736256 with embedded data `signData`. That last pair is the explicit concrete
premise: the generic `SignInitialData` gives the byte readback, and these two equations turn it
into `At s 16736256 signData`. Everything else (`pc`, `blank`, `clear`) is generic. -/

namespace Alias29.Images.Startup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem initialState_sign_at_data (submission : Submission)
    (input : ShrincsGolf.Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hsz : (submission.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (hdb : Riscv.dataBase (submission.image .sign) = 16736256)
    (hd : (submission.image .sign).data = signData) :
    At (initialState submission .sign input) 16736256 signData := by
  intro j hj
  have := initialState_sign_getByte_data submission input h hsz j (by rw [hd]; exact hj)
  rw [hdb] at this
  exact this.trans (List.getElem_of_eq hd _)

theorem initialState_sign_valid (submission : Submission)
    (input : ShrincsGolf.Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hsz : (submission.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (hk : submission.layout.secretKey = 0) (hm : submission.layout.message = 48)
    (hdb : Riscv.dataBase (submission.image .sign) = 16736256)
    (hd : (submission.image .sign).data = signData) :
    Valid (initialState submission .sign input) := by
  have hfit := dataBase_add_length_le (submission.image .sign) hsz
  unfold MEMORY_BYTES at hfit
  have hdata : Riscv.dataBase (submission.image .sign) +
      (submission.image .sign).data.length + 8 < 2 ^ 64 := by omega
  have hdb' : 423680 ≤ Riscv.dataBase (submission.image .sign) := by rw [hdb]; decide
  exact ⟨pcInitial submission .sign input,
    initialState_sign_at_data submission input h hsz hdb hd,
    initialState_sign_blank submission input hk hm hdb' hdata,
    initialState_sign_clear submission input hk hm hdb' hdata⟩

#print axioms initialState_sign_valid
end Alias29.Images.Startup
