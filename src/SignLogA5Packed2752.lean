import SignLogA5OwnerCuts2752

/-! Dry versions of the opening and pack transports on the installed image.
See SignLogA5OwnerCuts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
open Issue (Prefix TracePrefix Endpoint ownerStop packedState)
open Issue.Opening
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
variable {s t : MachineState} {n c : ℕ}

/- ReaderPhysicalUnique2752.md. No positive prefix of the packing suffix
can reach another successful owner return. -/
private structure FinalDry (h : Hash) (s t : MachineState) (n : ℕ) : Prop where
  run : Dry h s t n
  away : ∀ k, 0 < k → k ≤ n → ¬ Typed (Issue.observe image h ownerStop k s).1

private theorem FinalDry.refl (h : Hash) (s : MachineState) : FinalDry h s s 0 :=
  ⟨Dry.refl,fun _ a b => False.elim (by omega)⟩

private theorem FinalDry.step {h : Hash} (d : Dry h s t 1)
    (avoid : ∀ l, t.pc ≠ OwnerPath.resume l) : FinalDry h s t 1 := by
  refine ⟨d,?_⟩
  intro k pos le
  have eq : (Issue.observe image h ownerStop k s).1 = t := by
    rw [show k = 0+1 by omega,d.1 0]
    rfl
  rw [eq]
  rintro ⟨l,_,_,_,_,_,entry,_⟩
  exact avoid l entry.pc

private theorem FinalDry.trans {h : Hash} {u : MachineState} {m : ℕ}
    (a : FinalDry h s t n) (b : FinalDry h t u m) : FinalDry h s u (n+m) := by
  refine ⟨a.run.trans b.run,?_⟩
  intro k pos le
  by_cases low : k ≤ n
  · exact a.away k pos low
  · rw [show k = k-n+n by omega,a.run.1 (k-n)]
    exact b.away _ (by omega) (by omega)

private theorem stripAvoid (ok : Issue.Pack.Safe t ∨ t.pc = 0x74ac) :
    ∀ l, t.pc ≠ OwnerPath.resume l := by
  intro l eq
  rcases ok with safe|pc
  · have range : 0x621c ≤ t.pc.toNat ∧ t.pc.toNat < 0x69cc := of_decide_eq_true safe.pc
    rw [eq] at range
    cases l <;> exact absurd range (by decide)
  · rw [eq] at pc
    cases l <;> exact absurd pc (by decide)

private theorem nextAvoid (ok : Next t) : ∀ l, t.pc ≠ OwnerPath.resume l := by
  rcases ok with (main | ⟨aux,_⟩) | safe | reject
  · intro l eq
    rw [eq] at main
    cases l <;> exact absurd main (by decide)
  · intro l eq
    rw [eq] at aux
    cases l <;> exact absurd aux (by decide)
  · exact stripAvoid (.inl safe)
  · intro l eq
    rw [eq] at reject
    cases l <;> exact absurd reject (by decide)

private theorem dryDispatch (code : Branches image) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = OwnerPath.resume l) (ok : s.getReg .x10 = 1) :
    FinalDry h s (dispatched l s) 3 := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (OwnerPath.resume l + 4)
  let v := (s.setReg .x6 4).setPC (OwnerPath.resume l + 12)
  have load : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _
    rw [pc]
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = 1 from ok,show u.getReg .x6 = 4 from rfl]
    cases l <;> rfl
  have test' : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch b v rfl).trans rfl
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some (dispatched l s) := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = 1 from ok,show v.getReg .x0 = 0 from rfl]
    cases l <;> rfl
  have g : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have gu : ¬ ownerStop u := by
    unfold ownerStop
    rw [show u.pc = OwnerPath.resume l + 4 from rfl]
    cases l <;> decide
  have gv : ¬ ownerStop v := by
    unfold ownerStop
    rw [show v.pc = OwnerPath.resume l + 12 from rfl]
    cases l <;> decide
  have first : FinalDry h s u 1 := FinalDry.step (Dry.ordinary g load one) (by
    intro j
    change OwnerPath.resume l + 4 ≠ OwnerPath.resume j
    cases l <;> cases j <;> decide)
  have second : FinalDry h u v 1 := FinalDry.step (Dry.ordinary gu test two) (by
    intro j
    change OwnerPath.resume l + 12 ≠ OwnerPath.resume j
    cases l <;> cases j <;> decide)
  have last : FinalDry h v (dispatched l s) 1 := FinalDry.step (Dry.ordinary gv test' three) (by
    intro j
    change OwnerPath.entry l ≠ OwnerPath.resume j
    cases l <;> cases j <;> decide)
  exact (first.trans second).trans last

open Issue.Pack (Safe strip no_return positive shift_one)

private theorem dryStrip (code : CodeAt image 0x621c strip) (run : Steps Signer.image s n c t) (h : Hash)
    (start : Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    FinalDry h s t n := by
  induction run with
  | refl => exact FinalDry.refl h _
  | @step s u t i k d op step tail ih =>
    have safe : Safe s := by
      rcases start with ok | pc
      · exact ok
      have cost := no_return (.step op step tail) pc done h
      have := positive i
      omega
    obtain ⟨op',next⟩ := shift_one code safe op step
    have go : ¬ ownerStop s := by
      have range : 0x621c ≤ s.pc.toNat ∧ s.pc.toNat < 0x69cc := of_decide_eq_true safe.pc
      rintro (a|a) <;> rw [a] at range <;> exact absurd range (by decide)
    have one : FinalDry h s u 1 := FinalDry.step (Dry.ordinary go op' step) (stripAvoid next)
    rw [Nat.add_comm k 1]
    exact one.trans (ih next done)

private theorem dryTransport (shared : Windows image) (pack : CodeAt image 0x621c strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Next s) (done : t.pc = 0x74ac) :
    FinalDry h s t n := by
  induction run with
  | refl => exact FinalDry.refl h _
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared here op step
      have go : ¬ ownerStop s := by
        rcases here with main | ⟨aux,_⟩
        · rintro (a|a) <;> rw [a] at main <;> exact absurd main (by decide)
        · rintro (a|a) <;> rw [a] at aux <;> exact absurd aux (by decide)
      have one : FinalDry h s u 1 := FinalDry.step (Dry.ordinary go op' step) (nextAvoid next)
      rw [Nat.add_comm k 1]
      exact one.trans (ih next done)
    · exact dryStrip pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)

private theorem dryPath (shared : Layout image) (typed : Typed s) (h : Hash) :
    ∃ t n, FinalDry h s t n ∧ n ≤ 84842 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  obtain ⟨l,r,k,p,idx,sig,entry,count,ready,prof,eq⟩ := typed
  have beginRun := dryDispatch shared.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n,c,body,limit,out⟩ := selected entry
  obtain ⟨w,more,call,values,_,arg⟩ := OwnerCodec.assembled out count ready
  have valid : Signer.PackValid.Valid w.mem idx :=
    Signer.PackValue.fields_valid (values.trans eq)
  obtain ⟨z,d,cycles,run,le,cap,keep,high,temp,_⟩ :=
    Signer.PackValid.body (k := idx) call.pc (arg.trans prof) valid
  obtain ⟨y,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
  have ret : (Signer.PackTail.returned y 1).pc = 0x74ac := by
    change y.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,call.ra]
    rfl
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have old := (((body.trans more).trans run).trans copy).trans (Signer.PackTail.accept last)
  have path := dryTransport shared.opening shared.pack old h here ret
  have heightBound : height l ≤ 6 := by cases l <;> decide
  refine ⟨_,_,beginRun.trans path,by omega,ret,?_⟩
  exact (show (1 : Word) ≠ 0 by decide)

variable {h : Hash}

private theorem dryChecked (code : TailCode image) (pc : s.pc = 0x74ac) :
    FinalDry h s (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) 1 := by
  have op : fetch image s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  refine FinalDry.step ?_ ?_
  · apply Dry.ordinary (by unfold ownerStop; rw [pc]; decide) op
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
    simp only [CmpOp.eval, bne_iff_ne, show s.getReg .x0 = 0 from rfl]
    rfl
  · intro j
    change (if s.getReg .x10 ≠ 0 then (0x74b4 : Word) else 0x74b0) ≠ OwnerPath.resume j
    split <;> cases j <;> decide

private theorem dryTail (code : TailCode image) (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    FinalDry h s (packedState s) 3 := by
  have test := dryChecked code (h := h) pc
  rw [if_pos ok] at test
  let u := s.setPC 0x74b4
  let v := (s.setReg .x10 0).setPC 0x74b8
  have op : fetch image u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch_at code 2 _ rfl u rfl).trans rfl
  have mode : fetch image v = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at code 3 _ rfl v rfl).trans rfl
  have first : Dry h u v 1 :=
    Dry.ordinary (by change ¬ ((0x74b4 : Word) = 0x8ce8 ∨ (0x74b4 : Word) = 0x136c); decide) op rfl
  have last : Dry h v (packedState s) 1 :=
    Dry.ordinary (by change ¬ ((0x74b8 : Word) = 0x8ce8 ∨ (0x74b8 : Word) = 0x136c); decide) mode rfl
  have f := FinalDry.step first (by
    intro j
    change (0x74b8 : Word) ≠ OwnerPath.resume j
    cases j <;> decide)
  have g := FinalDry.step last (by
    intro j
    change (0x74bc : Word) ≠ OwnerPath.resume j
    cases j <;> decide)
  exact (test.trans f).trans g

theorem noLaterTyped (h : Hash) (typed : Typed s) (k : ℕ) (pos : 0 < k) :
    ¬ Typed (Issue.observe image h ownerStop k s).1 := by
  obtain ⟨x,n,beginPath,_,pc,ok⟩ := dryPath log_layout typed h
  have run := beginPath.trans (dryTail tail_code pc ok)
  by_cases le : k ≤ n+3
  · exact run.away _ pos le
  · have done : Endpoint image ownerStop (packedState x) :=
      .inr ⟨packed_fetch tail_code x,rfl⟩
    have avoid := run.away (n+3) (by omega) le_rfl
    rw [run.run.1.finish done le_rfl] at avoid
    rw [run.run.1.finish done (by omega : n+3 ≤ k)]
    exact avoid

#print axioms noLaterTyped

theorem packed (h : Hash) (s : MachineState) (typed : Typed s) :
    ∃ t n, Prefix image h ownerStop s t n ∧
      TracePrefix h ownerStop s t n [] ∧
      Endpoint image ownerStop t ∧ issued t = true ∧ n ≤ 84845 := by
  obtain ⟨x,n,beginPath,limit,pc,ok⟩ := dryPath log_layout typed h
  have run := beginPath.trans (dryTail tail_code pc ok)
  refine ⟨_,_,run.run.1,run.run.2,.inr ⟨packed_fetch tail_code x,rfl⟩,?_,by omega⟩
  rw [issued,packed_fetch tail_code x]
  rfl

#print axioms packed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
