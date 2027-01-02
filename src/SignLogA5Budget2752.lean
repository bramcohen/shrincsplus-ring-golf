import SignLogA5OwnerCuts2752
import SignLogA5History2752
import SignLogA5Front2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
open Issue (Prefix TracePrefix Endpoint ownerStop packedState)
open Issue.Opening
variable {s t : MachineState} {n c : ℕ}

private theorem dryDispatch (code : Branches image) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = OwnerPath.resume l) (ok : s.getReg .x10 = 1) :
    Dry h s (dispatched l s) 3 := by
  have d := dryTest code l s h pc ok (.inr rfl)
  rwa [if_neg (by decide)] at d

open Issue.Pack (Safe strip no_return positive shift_one)

private theorem dryStrip (code : CodeAt image 0x621c strip) (run : Steps Signer.image s n c t) (h : Hash)
    (start : Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    Dry h s t n := by
  induction run with
  | refl => exact Dry.refl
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
    have one : Dry h s u 1 := Dry.ordinary go op' step
    rw [Nat.add_comm k 1]
    exact one.trans (ih next done)

private theorem dryTransport (shared : Windows image) (pack : CodeAt image 0x621c strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Next s) (done : t.pc = 0x74ac) :
    Dry h s t n := by
  induction run with
  | refl => exact Dry.refl
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared here op step
      have go : ¬ ownerStop s := by
        rcases here with main | ⟨aux,_⟩
        · rintro (a|a) <;> rw [a] at main <;> exact absurd main (by decide)
        · rintro (a|a) <;> rw [a] at aux <;> exact absurd aux (by decide)
      have one : Dry h s u 1 := Dry.ordinary go op' step
      rw [Nat.add_comm k 1]
      exact one.trans (ih next done)
    · exact dryStrip pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)

private theorem dryPath (shared : Layout image) (typed : Typed s) (h : Hash) :
    ∃ t n, Dry h s t n ∧ n ≤ 84842 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  obtain ⟨l,r,k,p,idx,sig,entry,count,ready,prof,eq⟩ := typed
  have beginRun := dryDispatch shared.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n,c,body,limit,out⟩ := Issue.Opening.selected entry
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
    Dry h s (s.setPC (if s.getReg .x10 ≠ 0 then 0x74b4 else 0x74b0)) 1 := by
  have op : fetch image s = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  apply Dry.ordinary (by unfold ownerStop; rw [pc]; decide) op
  rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, pc]
  simp only [CmpOp.eval, bne_iff_ne, show s.getReg .x0 = 0 from rfl]
  rfl

private theorem dryTail (code : TailCode image) (pc : s.pc = 0x74ac) (ok : s.getReg .x10 ≠ 0) :
    Dry h s (packedState s) 3 := by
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
  exact (test.trans first).trans last

theorem packed (h : Hash) (s : MachineState) (typed : Typed s) :
    ∃ t n, Prefix image h ownerStop s t n ∧
      TracePrefix h ownerStop s t n [] ∧
      Endpoint image ownerStop t ∧ issued t = true ∧ n ≤ 84845 := by
  obtain ⟨x,n,beginPath,limit,pc,ok⟩ := dryPath log_layout typed h
  have run := beginPath.trans (dryTail tail_code pc ok)
  refine ⟨_,_,run.1,run.2,.inr ⟨packed_fetch tail_code x,rfl⟩,?_,by omega⟩
  rw [issued,packed_fetch tail_code x]
  rfl
end

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed log_not_issued)
open Alias29.U2752.Retained (Kept)
def pairedCounted (h : Hash) (p : Place) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u w i j, Prefix image h ownerStop s u i ∧ good h ownerStop (.leaf p) t w j ∧
    ((Typed u ∧ Typed w ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ b ∧ j+(l-45) ≤ CYCLE_LIMIT)

theorem ownerBodyFromPair {tree : MachineState} {h : Hash} {u s v : MachineState}
    {p : Place} {r : Salt} {a : BitVec 256} {y : ℕ}
    (pre : Prefix image h ownerStop u s 359) (fr : LowerFrame u s)
    (ok : HasCounts s) (bank : BankFrom tree s)
    (pair : pairedCounted h p s (ownerStart v r a p y) 700000000) :
    finished h ownerStop (.leaf p) (ownerStart v r a p y) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = some () →
      Succeeds image h u (700000359+1)) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = none →
      Miss u (haltRun h u).1 .owner (haltRun h u).2.steps 700000359 ∧
      HasCounts (haltRun h u).1 ∧ BankFrom tree (haltRun h u).1) := by
  have small : 700000359 ≤ CYCLE_LIMIT := by decide
  obtain ⟨x,w,i,j,left,right,alt⟩ := pair
  rcases alt with ⟨tx,tw,cost,room⟩ | ⟨k,l,cx,cw,stack,frame,cf,kept,cost,room⟩
  · obtain ⟨z,n,pz,tz,dz,issuedZ,nz⟩ := packed h w tw
    have rightPath := goodTrans h ownerStop (.leaf p) _ _ _ _ _ right ⟨pz,[],tz,by simp⟩
    have roomZ : j+n ≤ CYCLE_LIMIT := by omega
    refine ⟨⟨z,j+n,rightPath,dz,roomZ⟩,?_,?_⟩
    · intro _
      obtain ⟨m,b,pm,_,dm,issuedM,bm⟩ := packed h x tx
      have fit : 359+(i+b) ≤ 700000359 := by omega
      obtain ⟨state,steps⟩ := Issue.owner_result (pre.trans (left.trans pm)) dm (fit.trans small)
      apply (Issue.halt_link h u).success (b := 1)
      · rw [state]
        exact Issue.succeeds issuedM
      · rw [steps]
        omega
    · intro no
      have model := (Issue.owner_result rightPath.1 dz roomZ).1
      unfold owner at no
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at no
      change (if issued (haltRun h (ownerStart v r a p y)).1 then some () else none) =
        none at no
      simp only [model,issuedZ,if_true] at no
      contradiction
  · obtain ⟨z,pz,tz,pcz,_,_,_⟩ := ownerCut h w l cw
    have rightPath := goodTrans h ownerStop (.leaf p) _ _ _ _ _ right ⟨pz,[],tz,by simp⟩
    have done : Issue.Endpoint image ownerStop z := .inl (.inl pcz)
    refine ⟨⟨z,_,rightPath,done,room⟩,?_,?_⟩
    · intro yes
      have hit := Issue.owner_issue (h := h) (v := v) (r := r) (a := a) (p := p)
        (target := y) yes
      rw [(Issue.owner_result rightPath.1 done room).1,log_not_issued z pcz] at hit
      contradiction
    · intro _
      obtain ⟨m,pm,_,pcm,base,saved,cfm,km⟩ := ownerCutKept h x k cx
      have fit : 359+(i+(k-45)) ≤ 700000359 := by omega
      obtain ⟨state,steps⟩ := Issue.owner_result (pre.trans (left.trans pm))
        (.inl (.inl pcm)) (fit.trans small)
      rw [state,steps]
      exact ⟨⟨pcm,base.trans stack,fr.trans (frame.trans saved),fit⟩,
        counts s m ok (countTrans s x m cf cfm),bank.move (kept.trans km)⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed)
open Alias29.U2752.Retained (Kept)
def pairBudgetFor (P : MachineState → Prop) (h : Hash) (p : Place) (s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u w i j, good h ownerStop (.leaf p) s u i ∧ good h ownerStop (.leaf p) t w j ∧
    ((P u ∧ Typed w ∧ i+84845 ≤ L ∧ j+84845 ≤ R) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ L ∧ j+(l-45) ≤ R)

abbrev pairBudget := pairBudgetFor Typed

theorem pairBudgetFor.prepend {P : MachineState → Prop} {h : Hash} {p : Place} {s t a b : MachineState}
    {i j L R M N : ℕ} (tail : pairBudgetFor P h p a b L R)
    (left : good h ownerStop (.leaf p) s a i) (fr : LowerFrame s a) (cf : countFrame s a) (kept : Kept s a)
    (right : good h ownerStop (.leaf p) t b j) (ml : i+L ≤ M) (nr : j+R ≤ N) :
    pairBudgetFor P h p s t M N := by
  obtain ⟨u,w,m,n,pl,pr,alt⟩ := tail
  refine ⟨u,w,i+m,j+n,goodTrans h ownerStop (.leaf p) _ _ _ _ _ left pl,
    goodTrans h ownerStop (.leaf p) _ _ _ _ _ right pr,?_⟩
  rcases alt with ⟨a,b,c,d⟩ | ⟨k,l,ck,cl,sp,f,g,kp,c,d⟩
  · exact .inl ⟨a,b,by omega,by omega⟩
  · exact .inr ⟨k,l,ck,cl,sp,fr.trans f,countTrans _ _ _ cf g,kept.trans kp,by omega,by omega⟩

/-- Join the permitted physical and model first-seek traces to the search. -/
theorem Front.prependBudget {P : MachineState → Prop} {x : Paid}
    {d w u s a b : MachineState} {y : ℕ} (front : Front x d w y u s a b)
    (tail : pairBudgetFor P x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    pairBudgetFor P x.h x.p s (model x y) 700000000 CYCLE_LIMIT := by
  obtain ⟨i,left,il⟩ := front.actualTrace
  obtain ⟨j,path,jl⟩ := front.permittedRun
  have room : 33688580 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ front.jump path
  exact tail.prepend left front.lower front.counts front.kept both (by omega) (by omega)

theorem ownerBodyFromSeeks {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b)
    (tail : pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    finished x.h ownerStop (.leaf x.p) (model x y) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      Succeeds image x.h u (700000359+1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
      Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
      HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1) := by
  obtain ⟨a',b',i,j,left,right,alt⟩ := front.prependBudget tail
  exact ownerBodyFromPair (v := x.v) (r := x.r) (a := x.a) (p := x.p) (y := y)
    front.pre front.frame front.table front.topBank ⟨a',b',i,j,left.1,right,alt⟩
end

#print axioms pairBudgetFor.prepend
#print axioms Front.prependBudget
#print axioms ownerBodyFromSeeks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
