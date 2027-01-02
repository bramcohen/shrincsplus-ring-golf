import SignHT0Owner
import SignRingRun2752

/-! The owner callback in the composable run relation. A paid offer
performs one HASH. The miss label and an exhausted counter return to
the saved caller without any HASH. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {h : Tree} {s : MachineState}

/-- The same endpoint witnesses both evaluated cost and composable
execution. It can be used with either surrounding execution proof. -/
theorem issued_bounded (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (base : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (valid : Pair (regs s)) (tab : OfferZero.Table s)
    (hash : Hash) :
    let reply := hash (query s)
    ∃ t d c, Run hash s t 1 ∧ Done h s t reply ∧ d ≤ c ∧ c ≤ 12394 ∧
      (¬ drawn s reply → c ≤ 267) ∧
      (drawn s reply → c ≤ 3694 + 20*(OfferZero.selected (index reply)).1) ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1 := by
  dsimp only
  obtain ⟨a,pre,called⟩ := submit pc ctrl more valid
  obtain ⟨pkt,op⟩ := called.packet_run base
  let v := hash (query s)
  obtain ⟨u,n,c,steps,out,high,miss,hit⟩ := after_hash (called.answered v) base tab
  obtain ⟨t,k,post,le,done⟩ := resolve out ra valid
  have ask : Run hash (packet a) (answer a v) 1 := by
    unfold answer v
    rw [← op.input]
    exact .hash op.op op.mode op.valid (by rw [op.input]; rfl)
  have front : ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+40) s) =
      (evalWithAnswerFn hash (Riscv.execute image fuel (answer a v))).charge 169 1 := by
    intro fuel
    rw [show fuel + 40 = fuel + 1 + (22+17) from rfl,(pre.trans pkt).execute,
      evalWithAnswerFn_map,evaluated_hash_step hash fuel op.op op.mode op.valid,op.input,charge_charge]
    rfl
  have tail := steps.trans post
  have bound := Steps.le_cycles steps
  dsimp only [v] at hit
  refine ⟨t,n+k+40,c+k+169,.trans (.steps (pre.trans pkt)) (ask.trans (.steps tail)),done,
    by omega,by omega,fun no => by have := miss no; omega,fun yes => by have := hit yes; omega,?_⟩
  intro fuel
  simp only [show fuel + (n+k+40) = fuel + (n+k) + 40 by omega,front,tail.execute,
    evalWithAnswerFn_map,charge_charge,Nat.add_comm 169 (c+k)]

theorem issued (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (base : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (valid : Pair (regs s)) (tab : OfferZero.Table s)
    (hash : Hash) :
    ∃ t, Run hash s t 1 ∧ Done h s t (hash (query s)) := by
  obtain ⟨t,_,_,r,done,_⟩ := issued_bounded pc ctrl ra base more valid tab hash
  exact ⟨t,r,done⟩

theorem unpaid (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (none : count s = 0) (hash : Hash) :
    ∃ t, Run hash s t 0 ∧ Back h t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
      regs t = regs s ∧ t.mem = s.mem := by
  obtain ⟨t,e,p,x,b,g,m⟩ := exhausted pc ctrl ra none
  exact ⟨t,.steps e,⟨p,x⟩,b,g,m⟩

theorem missed (pc : s.pc = h.pc 55) (ctrl : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = h.link) (hash : Hash) :
    ∃ t, Run hash s t 0 ∧ Back h t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
      regs t = regs s ∧ t.mem = s.mem := by
  obtain ⟨t,e,p,x,b,g,m⟩ := miss_return pc ctrl ra
  exact ⟨t,.steps e,⟨p,x⟩,b,g,m⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
