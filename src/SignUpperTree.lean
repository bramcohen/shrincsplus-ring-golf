import SignUpperCallback
import StepsVerificationPaths

/-! One complete lower tree offer. Both the gate miss and the screen
return go back through the same concrete caller instructions. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h l : Tree} {s u t : MachineState} {a : BitVec 256}

structure Completed (h : Tree) (s t : MachineState) (a : BitVec 256) : Prop
    extends Done h s t (status h s a) where
  pad : t.getMem 0x18f8 = refusals h s a
  output : drawn h s a → UpperDecode.Output h t (index h a)

theorem Completed.table (done : Completed h s t a) (tab : UpperDecode.Table l s) :
    UpperDecode.Table l t := done.toDone.table tab

theorem Completed.keeps (done : Completed h s t a) : Keeps s t := by
  intro p hp
  have high := hp.bounds
  apply done.frame
  · refine ⟨by unfold Outside; omega,by omega,by omega,?_⟩
    rintro rfl
    exact absurd high (by decide)
  · rintro rfl
    exact absurd high (by decide)

/-- Even a matching, screened draw needs to pass the tree's twin check. -/
theorem Completed.selected_iff (done : Completed h s t a) :
    Back h t 1 ↔ drawn h s a ∧ (layer h.idx).Screened (decoded h a) ∧ ¬ Veto s := by
  have hit : status h s a = 1 ↔ drawn h s a ∧ (layer h.idx).Screened (decoded h a) := by
    by_cases ok : drawn h s a ∧ (layer h.idx).Screened (decoded h a)
    · exact iff_of_true (by rw [status,if_pos ok.1,if_pos ok.2]) ok
    · refine iff_of_false ?_ ok
      unfold status
      split_ifs <;> first | decide | exact (ok ⟨by assumption,by assumption⟩).elim
  rw [← and_assoc,← hit]
  cases done.exit with
  | stop four exit =>
    exact iff_of_false (fun yes => absurd (yes.2.symm.trans exit.2) (by decide))
      (fun yes => absurd (yes.1.symm.trans four) (by decide))
  | last no _ exit =>
    exact iff_of_false (fun yes => absurd (yes.2.symm.trans exit.2) (by decide))
      (fun yes => absurd (yes.1.symm.trans no) (by decide))
  | resume no _ go =>
    exact iff_of_false (fun yes => absurd (yes.2.symm.trans go.src) (by decide))
      (fun yes => absurd (yes.1.symm.trans no) (by decide))
  | veto _ bad exit =>
    exact iff_of_false (fun yes => absurd (yes.2.symm.trans exit.2) (by decide))
      (fun yes => yes.2 bad)
  | select yes good exit _ =>
    exact iff_of_true exit ⟨yes,good⟩

theorem finish_offer (decision : Decision h s u a) (ra : s.getMem 0xb2000 = h.link)
    (valid : Pair (regs s)) : ∃ t k, Steps image u k k t ∧ k ≤ 25 ∧ Completed h s t a := by
  have choices : status h s a = 0 ∨ status h s a = 1 ∨ status h s a = 4 := by
    unfold status
    split_ifs <;> simp
  obtain ⟨t,k,r,b,done,mem⟩ := resolve decision.back ra valid choices
  refine ⟨t,k,r,b,done,(mem _ (by decide)).trans decision.pad,?_⟩
  exact fun yes => digits_preserved (decision.output yes)
    (fun p hi => mem p (by rintro rfl; exact absurd hi (by decide)))

/-- The one HASH costs 169 cycles up to the gate, then the tree
takes at most 25 cycles after the callback. -/
theorem run (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = h.link) (base : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (valid : Pair (regs s)) (tab : UpperDecode.Table h s)
    (hash : Hash) :
    let reply := hash (query h s)
    ∃ t d c, Completed h s t reply ∧ d ≤ c ∧ c ≤ 12373 ∧
      (¬ drawn h s reply → c ≤ 267) ∧
      (drawn h s reply → c ≤ 194 + hitCost h reply) ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1 := by
  dsimp only
  obtain ⟨u,out,issued⟩ := through_hash pc ctrl base more valid hash
  obtain ⟨w,n,c,e,r,high,miss,hit⟩ := after_hash out base tab
  obtain ⟨t,k,f,le,done⟩ := finish_offer r ra valid
  have steps := e.trans f
  have bound := Steps.le_cycles e
  refine ⟨t,n+k+40,c+k+169,done,by omega,by omega,
    fun no => by have := miss no; omega,fun yes => by have := hit yes; omega,?_⟩
  intro fuel
  simp only [show fuel + (n+k+40) = fuel + (n+k) + 40 by omega, issued, steps.execute,
    evalWithAnswerFn_map, charge_charge, Nat.add_comm 169 (c+k)]

theorem empty (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = h.link) (none : count s = 0) (hash : Hash) :
    ∃ t, Back h t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+5) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge 5 0 := by
  obtain ⟨t,e,p,x,b,g,m⟩ := exhausted pc ctrl ra none
  exact ⟨t,⟨p,x⟩,b,g,m,fun fuel => by rw [e.execute,evalWithAnswerFn_map]⟩

end Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
