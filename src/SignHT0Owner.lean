import SignHT0Return
import StepsVerificationPaths

/-! Full owner offer, including the one-block HASH and the owner
decision after the screen. No callback assumptions remain. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

/-- An owner pays 40 instructions and 169 cycles through the HASH. -/
theorem run (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (base : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (valid : Pair (regs s)) (tab : OfferZero.Table s)
    (hash : Hash) :
    let reply := hash (query s)
    ∃ t d c, Done h s t reply ∧ d ≤ c ∧ c ≤ 12394 ∧
      (¬ drawn s reply → c ≤ 267) ∧
      (drawn s reply → c ≤ 3694 + 20*(OfferZero.selected (index reply)).1) ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1 := by
  dsimp only
  obtain ⟨u,out,issued⟩ := through_hash pc ctrl base more valid hash
  obtain ⟨w,n,c,e,r,high,miss,hit⟩ := after_hash out base tab
  obtain ⟨t,k,f,le,done⟩ := resolve r ra valid
  have steps := e.trans f
  have bound := Steps.le_cycles e
  refine ⟨t,n+k+40,c+k+169,done,by omega,by omega,
    fun no => by have := miss no; omega,fun yes => by have := hit yes; omega,?_⟩
  intro fuel
  simp only [show fuel + (n+k+40) = fuel + (n+k) + 40 by omega, issued, steps.execute,
    evalWithAnswerFn_map, charge_charge, Nat.add_comm 169 (c+k)]

/-- Exhaustion short-circuits before the callback and uses no HASH block. -/
theorem empty (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (none : count s = 0) (hash : Hash) :
    ∃ t, Back h t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+5) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge 5 0 := by
  obtain ⟨t,e,p,x,b,g,m⟩ := exhausted pc ctrl ra none
  exact ⟨t,⟨p,x⟩,b,g,m,fun fuel => by rw [e.execute,evalWithAnswerFn_map]⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
