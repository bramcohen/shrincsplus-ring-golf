import SignLogHT3Steps2752
import LeafTreeRun

/-! See docs/reduction/SignLogHT3Window2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Builder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3Clear (Within)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {h : Hash} {k : Nat}

theorem Inside.region (a : Inside s) (r : Word) : HT3Clear.Inside (relink r s) := by
  rw [a.active]
  change 0x5808 ≤ s.pc.toNat ∧ s.pc.toNat < 0x621c
  have start : base.toNat = 0x5e04 := rfl
  have stop : tailPC.toNat = 0x6100 := rfl
  simp only [Inside,body,helper,decide_eq_true_eq] at a
  omega

private theorem prepend (a : HT3Clear.Inside s) (rest : Within h t k)
    (same : ∀ n, (evalWithAnswerFn h (Riscv.execute Signer.image (n+1) s)).state =
      (evalWithAnswerFn h (Riscv.execute Signer.image n t)).state) :
    Within h s (k+1) := by
  intro n hn
  cases n with
  | zero => rw [evaluated_execute_zero]; exact a
  | succ n => rw [same]; exact rest n (by omega)

theorem Invariant.within (inv : Invariant s) (r : Word)
    (live : (evalWithAnswerFn h (Riscv.execute Signer.image k s)).exit = .unfinished) :
    Within h (relink r s) k := by
  induction k generalizing s with
  | zero => intro n hn; omega
  | succ n ih =>
    rcases hf : fetch Signer.image s with _ | i
    · rw [evaluated_fetch_none h n hf] at live
      cases live
    have here := (inv.fetched hf).2.1
    have op : fetch Signer.image (relink r s) = some i := by rw [here.active]; exact hf
    rcases Classical.em (i = .base .ECALL) with e|ne
    · subst i
      by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · rw [evaluated_hash_step h n hf ok.1 ok.2,Execution.charge_exit] at live
        obtain ⟨next,eq⟩ := inv.hash r (h (hashInput s)) hf
        refine prepend (here.region r) (ih next live) ?_
        intro j
        have mode : (relink r s).getReg .x5 = 0 := by rw [here.active]; exact ok.1
        have valid : hashArgumentsValid (relink r s) = true := by rw [here.active]; exact ok.2
        have input : hashInput (relink r s) = hashInput s := by rw [here.active] <;> rfl
        rw [evaluated_hash_step h j op mode valid,input,eq] <;> rfl
      by_cases halt : s.getReg .x5 = 1#64
      · rw [evaluated_halt h n hf halt] at live
        split at live <;> cases live
      by_cases mode : s.getReg .x5 = 0
      · have bad : hashArgumentsValid s = false := by
          cases e : hashArgumentsValid s
          · rfl
          · exact absurd ⟨mode,e⟩ ok
        rw [evaluated_ecall_rejected h n hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h n hf mode halt] at live
      cases live
    rcases hs : ordinaryStep s i with _ | t
    · rw [evaluated_ordinary_none h n hf ne hs] at live
      cases live
    rw [evaluated_ordinary_step h n hf hs,Execution.charge_exit] at live
    obtain ⟨next,step⟩ := inv.ordinary r hf hs
    refine prepend (here.region r) (ih next live) ?_
    intro j
    rw [evaluated_ordinary_step h j op step] <;> rfl

theorem within (h : Hash) (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0) :
    Within h s 31165283 := by
  let a := s.setReg .x1 0
  have here : Inside a := .inl (by change body s.pc = true; rw [pc]; decide)
  have inv : Invariant a := ⟨rfl,.inr here⟩
  have start : relink (s.getReg .x1) a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨t,path,_⟩ := LeafAll.tree (s := a) .sign pc zero rfl h
  have cut := path 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have live : (evalWithAnswerFn h (Riscv.execute Signer.image 31165283 a)).exit = .unfinished :=
    congrArg Execution.exit cut
  have stays := inv.within (s.getReg .x1) live
  rw [start] at stays
  exact stays

theorem tree {seed : BitVec 128} (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+31165283) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 88986548 380723) ∧
      LeafAll.Returned .sign h seed s t := by
  obtain ⟨t,path,out⟩ := LeafAll.tree .sign pc zero key h
  exact ⟨t,HT3Clear.runs (within h pc zero) path,out⟩

end Alias29.U2752.SignerLog.HT3Builder
