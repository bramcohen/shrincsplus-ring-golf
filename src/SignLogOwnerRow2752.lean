import SignLogOwnerFinish2752
import SignPackRun
import SignOwnerReturned
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height entry resume height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

theorem dispatch_steps {im : Image} (code : Branches im) (l : Height) (s : MachineState)
    (pc : s.pc = resume l) (ok : s.getReg .x10 = 1) :
    Steps im s 3 3 (dispatched l s) := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (resume l + 4)
  let v := (s.setReg .x6 4).setPC (resume l + 12)
  have load : fetch im s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _
    rw [pc]
  have test : fetch im u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = 1 from ok,show u.getReg .x6 = 4 from rfl]
    cases l <;> rfl
  have test' : fetch im v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch b v rfl).trans rfl
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some (dispatched l s) := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = 1 from ok,show v.getReg .x0 = 0 from rfl]
    cases l <;> rfl
  exact .step load one (.step test two (.step test' three (.refl _)))

variable {l : Height} {s : MachineState} {k r : ℕ} {p : Lower.Pairs}

theorem selected_cost (atOwner : OwnerCodec.Returned l r k p s) :
    ∃ t n c, Steps Signer.image (dispatched l s) n c t ∧ n ≤ 670*height l+3 ∧ c ≤ 676*height l+3 ∧
      OwnerPath.Output l r k p s t := by
  let u := dispatched l s
  have mem : u.mem = s.mem := rfl
  have same : OwnerPath.Frame k 0 s u := fun x _ => congrFun mem x
  have room : k+0 ≤ 38 := by have := atOwner.size; omega
  obtain ⟨t,n,c,body,nc,cap,out⟩ := OwnerPath.after_dispatch (l := l) (s := u) rfl atOwner.base
    atOwner.row atOwner.path atOwner.size atOwner.left atOwner.right
    (same.trail room atOwner.trail) (same.table room atOwner.table)
  refine ⟨t,n,c,body,nc,cap,out.pc,out.base,out.child,out.other,out.cursor,out.path,?_,
    fun x hx w => (out.frame x hx w).trans (congrFun mem x)⟩
  intro q hq
  rw [out.strip q hq,same.record_eq room atOwner.trail _ (Nat.sub_le _ _)]

variable {im : Image} {t : MachineState} {n c : ℕ}

theorem pack_steps (code : CodeAt im 0x621c Pack.strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Pack.Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    Steps im s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step tail ih =>
    have safe : Pack.Safe s := by
      rcases start with ok | pc
      · exact ok
      have cost := Pack.no_return (.step op step tail) pc done h
      have := Pack.positive i
      omega
    obtain ⟨op',next⟩ := Pack.shift_one code safe op step
    exact .step op' step (ih next done)

theorem opening_steps (shared : Layout im) (run : Steps Signer.image s n c t)
    (h : Hash) (start : Next s) (done : t.pc = 0x74ac) :
    Steps im s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared.opening here op step
      exact .step op' step (ih next done)
    · exact pack_steps shared.pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {im : Image} {h : Hash} {post : MachineState → Prop} {s : MachineState}

theorem status_step (code : TailCode im) (pc : s.pc = 0x74ac) :
    Steps im s 1 1 (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) := by
  have op : fetch im s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
  simp only [CmpOp.eval,bne_iff_ne,show s.getReg .x0 = 0 from rfl]
  rfl

theorem status_pass (code : TailCode im) (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    FixedSegment im h post s 0 4 := by
  have test := status_step code pc
  rw [if_pos ok] at test
  let u := s.setPC 0x74b4
  let v := (s.setReg .x10 0).setPC 0x74b8
  have op : fetch im u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch_at code 2 _ rfl u rfl).trans rfl
  have mode : fetch im v = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at code 3 _ rfl v rfl).trans rfl
  have body : Steps im u 2 2 (packedState s) :=
    .step op rfl (.step mode rfl (.refl _))
  have halt : FixedSegment im h post (packedState s) 0 1 :=
    .closed (.stop (packed_fetch code s) rfl)
  exact .steps (test.trans body) halt

theorem status_fail (code : TailCode im)
    (reject : ∀ t : MachineState, t.pc = 0x136c → FixedSegment im h post t 0 3)
    (pc : s.pc = 0x74ac) (bad : s.getReg .x10 = 0) :
    FixedSegment im h post s 0 5 := by
  have test := status_step code pc
  rw [if_neg (not_not.mpr bad)] at test
  let u := s.setPC 0x74b0
  have op : fetch im u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
    (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have step : ordinaryStep u (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) =
      some (s.setPC 0x136c) := by
    change some (s.setPC (0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
    rw [show 0x74b0 + signExtend21 (BitVec.ofInt 21 (-24900)) = 0x136c by decide +kernel]
  have body : Steps im u 1 1 (s.setPC 0x136c) := .step op step (.refl _)
  exact .steps (test.trans body) (reject _ rfl)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {im : Image} {s t : MachineState} {h : Hash} {post : MachineState → Prop}
  {l : Height} {r k n c : ℕ} {p : Lower.Pairs}

theorem pack_segment (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h post u 0 3)
    (start : Next s) (prefixRun : Steps Signer.image s n c t)
    (pc : t.pc = 0x621c) (ra : t.getReg .x1 = 0x74ac) :
    FixedSegment im h post s 0 (c+80439) := by
  obtain ⟨u,d,f,body,_,cap,save,site⟩ := Signer.PackRun.body pc
  rcases site with fail | ⟨high,_,_,_,_,temp,_⟩
  · have ret : (Signer.PackTail.returned u 0).pc = 0x74ac := by
      change u.getReg .x1 &&& ~~~1#64 = _
      rw [save,ra]
      rfl
    have old := (prefixRun.trans body).trans (Signer.PackTail.refuse fail)
    have run := opening_steps shared old h start ret
    exact (FixedSegment.steps run (status_fail code reject ret rfl)).weaken le_rfl (by omega)
  · obtain ⟨v,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
    have ret : (Signer.PackTail.returned v 1).pc = 0x74ac := by
      change v.getReg .x1 &&& ~~~1#64 = _
      rw [regs .x1 (by decide),save,ra]
      rfl
    have old := ((prefixRun.trans body).trans copy).trans (Signer.PackTail.accept last)
    have run := opening_steps shared old h start ret
    have finish : FixedSegment im h post (Signer.PackTail.returned v 1) 0 4 :=
      status_pass code ret (show (1 : Word) ≠ 0 by decide)
    exact (FixedSegment.steps run finish).weaken le_rfl (by omega)

theorem selected_segment (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h post u 0 3)
    (back : OwnerCodec.Returned l r k p s) (count : k + height l = 36)
    (ready : Reveal.Opening.Ready (OwnerCodec.tip r p s)) :
    FixedSegment im h post s 0 84945 := by
  have beginRun := dispatch_steps shared.dispatch l s back.pc back.ok
  obtain ⟨u,d,f,body,_,limit,out⟩ := selected_cost back
  obtain ⟨w,more,call,_⟩ := OwnerCodec.assembled out count ready
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have tail := pack_segment shared code reject here (body.trans more) call.pc call.ra
  have heightBound : height l ≤ 6 := by cases l <;> decide
  exact (FixedSegment.steps beginRun tail).weaken le_rfl (by omega)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
open Stores.OwnerOffer.Callback (Done)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {im : Image} {s t : MachineState} {h : Hash} {post : MachineState → Prop}
  {l : Height} {r k : ℕ} {p : Lower.Pairs} {a : BitVec 256}

theorem reject_post (reject : ∀ u : MachineState, u.pc = 0x136c →
    FixedSegment im h (fun _ => False) u 0 3) (u : MachineState) (pc : u.pc = 0x136c) :
    FixedSegment im h post u 0 3 :=
  (reject u pc).bind (b' := 0) (o' := 0) fun _ nope => False.elim nope

theorem Typed.terminal (ok : Typed s) (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3) :
    FixedSegment im h post s 0 84945 := by
  obtain ⟨_,_,_,_,_,_,back,count,ready,_⟩ := ok
  exact selected_segment shared code (reject_post reject) back count ready

theorem selected_terminal (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3)
    (done : Done (OwnerFinish.tree l) s t a) (hit : t.getReg .x10 = 1)
    (route : OwnerFinish.Route l r k p s) (count : k + height l = 36)
    (records : OwnerFinish.Records (OwnerCodec.tip r p s)) :
    FixedSegment im h post t 0 84945 := by
  obtain ⟨draw,good⟩ := done.selected_iff.mp hit
  exact selected_segment shared code (reject_post reject)
    (OwnerFinish.returned done draw good route) count
    (OwnerFinish.ready done (OwnerFinish.selected done draw good).2 records)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def SelectedReturn (s : MachineState) : Prop :=
  ∃ (l : Height) (r k : ℕ) (p : Lower.Pairs), OwnerCodec.Returned l r k p s ∧
    k + height l = 36 ∧ Reveal.Opening.Ready (OwnerCodec.tip r p s)

theorem Typed.selected_return {s : MachineState} (ok : Typed s) : SelectedReturn s := by
  obtain ⟨l,r,k,p,_,_,back,count,ready,_⟩ := ok
  exact ⟨l,r,k,p,back,count,ready⟩

def searchOrdinary : ℕ :=
  11*(173287348-12250^2) + 2560*24500 + 764*63620 + 206*1150000

theorem owner_row {im : Image} {h : Hash} {s : MachineState}
    {menu search failed cut : MachineState → Prop}
    (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3)
    (ring : FixedSegment im h menu s 807293 45051910)
    (menus : ∀ u, menu u → FixedSegment im h search u (13504*49) (13504*2630))
    (seek : ∀ u, search u → FixedSegment im h (fun t => SelectedReturn t ∨ failed t)
      u (2*63620+1150000) searchOrdinary)
    (retry : ∀ u, failed u → FixedSegment im h cut u 0 4000000) :
    FixedSegment im h cut s 2746229 688266438 := by
  have close : ∀ t, SelectedReturn t ∨ failed t → FixedSegment im h cut t 0 4000000 := by
    rintro t (⟨l,r,k,p,back,count,ready⟩ | fail)
    · have run : FixedSegment im h cut t 0 84945 :=
        selected_segment shared code (reject_post reject) back count ready
      exact run.weaken le_rfl (by decide)
    · exact retry t fail
  exact ((ring.bind menus).bind seek).bind close
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
