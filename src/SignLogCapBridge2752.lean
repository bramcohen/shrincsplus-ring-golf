import SignLogCapIssuePeel2752
import SignLogOwnerReturn2752
import SignLogOwnerLayout2752
import SignPackWire
import SignLogCapIssueUnique2752
import SignLogCapIssueHalt2752
import SignLogSelectedCuts2752

namespace Alias29.U2752.SignerLog.CapIssue
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {im : Image} {h : Hash} {s u v T : MachineState} {i : Instruction} {q : Query}
    {n k c : ℕ} {P : MachineState → Prop}


inductive Ticks (im : Image) (h : Hash) (T : MachineState) : ℕ → MachineState → Prop where
  | done : Ticks im h T 0 T
  | step {s u : MachineState} {i : Instruction} {n : ℕ} (op : fetch im s = some i)
      (st : ordinaryStep s i = some u) (tail : Ticks im h T n u) : Ticks im h T (n+1) s
  | hash {s : MachineState} {q : Query} {n : ℕ} (op : Issued.QueryAt im q s)
      (tail : Ticks im h T n (writeHash s (h q))) : Ticks im h T (n+1) s

theorem Ticks.of_steps (run : Steps im s k c u) (tail : Ticks im h T n u) :
    Ticks im h T (n+k) s := by
  induction run with
  | refl => exact tail
  | step hf hs _ ih => exact .step hf hs (ih tail)

theorem Ticks.of_path (path : Issued.Path h im False (fun x => x = T) s) :
    ∃ n, Ticks im h T n s := by
  induction path with
  | next hp => exact ⟨0,hp ▸ .done⟩
  | steps run _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,Ticks.of_steps run t⟩
  | hash op _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,.hash op t⟩
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

theorem Ticks.peel_one (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (op : fetch im s = some i) (st : ordinaryStep s i = some u) :
    ∃ m, n = m+1 ∧ Ticks im h T m u := by
  cases run with
  | done => exact absurd (Option.some.inj (op.symm.trans halt.op)) (ordinaryStep_ne_ecall st)
  | step op' st' tail =>
    rw [op] at op'
    cases Option.some.inj op'
    rw [st] at st'
    cases Option.some.inj st'
    exact ⟨_,rfl,tail⟩
  | hash call _ => exact absurd (Option.some.inj (op.symm.trans call.op)) (ordinaryStep_ne_ecall st)

theorem Ticks.peel_hash (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (call : Issued.QueryAt im q s) : ∃ m, n = m+1 ∧ Ticks im h T m (writeHash s (h q)) := by
  cases run with
  | done => exact absurd (call.mode.symm.trans halt.mode) (by decide)
  | step op' st' _ =>
    exact absurd (Option.some.inj (op'.symm.trans call.op)) (ordinaryStep_ne_ecall st')
  | hash call' tail =>
    have e := call'.input.symm.trans call.input
    subst e
    exact ⟨_,rfl,tail⟩

theorem Ticks.peel_steps (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (pre : Steps im s k c u) : ∃ m, m ≤ n ∧ Ticks im h T m u := by
  induction pre generalizing n with
  | refl => exact ⟨n,le_rfl,run⟩
  | step hf hs _ ih =>
    obtain ⟨m,e,r⟩ := run.peel_one halt hf hs
    obtain ⟨m',le,r'⟩ := ih r
    exact ⟨m',by omega,r'⟩

theorem Ticks.peel (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (pre : Issued.Path h im False (fun x => x = v) s) : ∃ m, m ≤ n ∧ Ticks im h T m v := by
  induction pre generalizing n with
  | next hp => exact ⟨n,le_rfl,hp ▸ run⟩
  | steps run' _ ih =>
    obtain ⟨m,le,r⟩ := run.peel_steps halt run'
    obtain ⟨m',le',r'⟩ := ih r
    exact ⟨m',by omega,r'⟩
  | hash call _ ih =>
    obtain ⟨m,e,r⟩ := run.peel_hash halt call
    obtain ⟨m',le',r'⟩ := ih r
    exact ⟨m',by omega,r'⟩
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim


def Positive (h : Hash) (im : Image) (s v : MachineState) : Prop :=
  (∃ i u, fetch im s = some i ∧ ordinaryStep s i = some u ∧
      Issued.Path h im False (fun x => x = v) u) ∨
    (∃ q, Issued.QueryAt im q s ∧ Issued.Path h im False (fun x => x = v) (writeHash s (h q)))

theorem Positive.path (pos : Positive h im s v) : Issued.Path h im False (fun x => x = v) s := by
  rcases pos with ⟨i,u,op,st,tail⟩|⟨q,call,tail⟩
  · exact .steps (.step op st (.refl u)) tail
  · exact .hash call tail

theorem Positive.lt (pos : Positive h im s v) (run : Ticks im h T n s) (halt : Issued.Halt im T) :
    ∃ m, m < n ∧ Ticks im h T m v := by
  rcases pos with ⟨i,u,op,st,tail⟩|⟨q,call,tail⟩
  · obtain ⟨m,e,r⟩ := run.peel_one halt op st
    obtain ⟨m',le,r'⟩ := r.peel halt tail
    exact ⟨m',by omega,r'⟩
  · obtain ⟨m,e,r⟩ := run.peel_hash halt call
    obtain ⟨m',le,r'⟩ := r.peel halt tail
    exact ⟨m',by omega,r'⟩


theorem path_cont (past : Issued.Path h im False (fun x => x = v) s)
    (rest : Issued.Path h im True P v) : Issued.Path h im True P s := by
  induction past with
  | next hp => exact hp ▸ rest
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

section
variable {J O Q : MachineState → Prop}

theorem search_loop_ticks (halt : Issued.Halt im T)
    (seek : ∀ x, J x → Issued.Path h im False (fun y => y = T) x →
      ∃ v, Positive h im x v ∧ (Q v ∨ O v))
    (callback : ∀ v, O v → Issued.Path h im False (fun y => y = T) v →
      ∃ y, Issued.Path h im False (fun z => z = y) v ∧ (Q y ∨ J y))
    (fin : ∀ y, Q y → Issued.Path h im False (fun z => z = T) y → Issued.Path h im True P y) :
    ∀ N x, J x → Issued.Path h im False (fun y => y = T) x → Ticks im h T N x →
      Issued.Path h im True P x := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x jx arr run
    obtain ⟨v,pos,out⟩ := seek x jx arr
    obtain ⟨m,lt,rv⟩ := pos.lt run halt
    have av := CapIssue.peel pos.path arr halt
    refine path_cont pos.path ?_
    rcases out with qv|ov
    · exact fin v qv av
    · obtain ⟨y,pre,next⟩ := callback v ov av
      obtain ⟨m',le,ry⟩ := rv.peel halt pre
      have ay := CapIssue.peel pre av halt
      refine path_cont pre ?_
      rcases next with qy|jy
      · exact fin y qy ay
      · exact ih m' (by omega) y jy ay ry



theorem search_loop (halt : Issued.Halt im T)
    (seek : ∀ x, J x → Issued.Path h im False (fun y => y = T) x →
      ∃ v, Positive h im x v ∧ (Q v ∨ O v))
    (callback : ∀ v, O v → Issued.Path h im False (fun y => y = T) v →
      ∃ y, Issued.Path h im False (fun z => z = y) v ∧ (Q y ∨ J y))
    (fin : ∀ y, Q y → Issued.Path h im False (fun z => z = T) y → Issued.Path h im True P y)
    (jx : J s) (arr : Issued.Path h im False (fun y => y = T) s) :
    Issued.Path h im True P s := by
  obtain ⟨N,run⟩ := Ticks.of_path arr
  exact search_loop_ticks halt seek callback fin N s jx arr run
end
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
open SignerLog.Scan.TargetStages.Issue (packedState)
open SignerLog.Scan.TargetStages.Issue.Opening
def TypedSig (s : MachineState) (k : Fin 4) (sig : Wire.Sig2752 k) : Prop :=
  ∃ (l : Height) (r n : ℕ) (p : Lower.Pairs),
    OwnerCodec.Returned l r n p s ∧ n + height l = 36 ∧
    Reveal.Opening.Ready (OwnerCodec.tip r p s) ∧ s.getMem 0x1900 = HT3.word k.val ∧
    OwnerCodec.fields l r p s = Wire.fields sig

variable {s : MachineState} {h : Hash} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem TypedSig.halt (typed : TypedSig s k sig) (h : Hash) :
    ∃ T, Arrived s h T ∧ Issued.Halt SignerLog.History.im T ∧
      readOutput sub.sizes sub.layout .sign T = Wire.pack sig := by
  obtain ⟨l,r,n,p,entry,count,ready,prof,eq⟩ := typed
  have beginRun := SignerLog.Scan.TargetStages.Issue.Opening.dispatch log_layout.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n',c,body,limit,out⟩ := SignerLog.Scan.TargetStages.Issue.Opening.selected entry
  obtain ⟨w,more,call,values,same,arg⟩ := OwnerCodec.assembled out count ready
  have valid : Signer.PackValid.Valid w.mem k :=
    Signer.PackValue.fields_valid (values.trans eq)
  obtain ⟨z,d,cycles,run,le,cap,keep,at68,temp,hold⟩ :=
    Signer.PackValid.body (k := k) call.pc (arg.trans prof) valid
  obtain ⟨y,copy,last,regs,high,frame⟩ := Signer.PackTail.transfer at68 temp
  have ret : (Signer.PackTail.returned y 1).pc = 0x74ac := by
    change y.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,call.ra]
    rfl
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have old := (((body.trans more).trans run).trans copy).trans (Signer.PackTail.accept last)
  have path := SignerLog.Scan.TargetStages.Issue.Opening.transport log_layout.opening log_layout.pack old h here ret
  let t := Signer.PackTail.returned y 1
  have fin := SignerLog.Scan.TargetStages.Issue.packed (h := h) (s := t) ret
    (show (1 : Word) ≠ 0 by decide)
  refine ⟨packedState t,arrived_of_prefix ((beginRun.trans path).trans fin),?_,?_⟩
  · exact ⟨SignerLog.Scan.TargetStages.Issue.packed_op t,rfl,rfl⟩
  · have prof' : w.getMem 0x1900 = BitVec.ofNat 64 k.val := same.trans prof
    have bytes : readBuffer t 80 2752 = Signer.PackTail.signature z :=
      Signer.PackTail.assembled (t := t) high frame
    have enc := Signer.PackValue.result (s := w) k prof' hold bytes
    have wire := enc.wire prof' (values.trans eq)
    exact wire
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {sa : Salt}


theorem salt_triple (lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)) (pad : s.getMem 0x70010 = 0) :
    (Signer.PackValue.triple s.mem 0).toNat = sa.val := by
  change (s.getMem 0x70010 ++ (s.getMem 0x70008 ++ s.getMem 0x70000)).toNat = _
  rw [pad,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70008 ++ s.getMem 0x70000).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70000).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl,
    lo,hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have small := ZMod.val_lt sa
  omega

theorem field_zero (l : OwnerPath.Height) (r : ℕ) (p : Lower.Pairs) :
    (OwnerCodec.fields l r p s).headD 0 = (Signer.PackValue.triple s.mem 0).toNat := by
  unfold OwnerCodec.fields
  rw [show List.range 180 = 0 :: (List.range 179).map Nat.succ from List.range_succ_eq_map (n := 179),
    List.map_cons, List.headD_cons]
  simp [OwnerCodec.replacement, OwnerCodec.pathField]

theorem TypedSig.salt (typed : TypedSig s k sig)
    (lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)) (pad : s.getMem 0x70010 = 0) :
    sig.salt.val = sa.val := by
  obtain ⟨l,r,n,p,_,_,_,_,eq⟩ := typed
  have head : (OwnerCodec.fields l r p s).headD 0 = (Wire.fields sig).headD 0 := by rw [eq]
  rw [field_zero] at head
  exact head.symm.trans (salt_triple lo hi pad)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
variable {z y : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {k : Fin 4} {sig : Wire.Sig2752 k}


def HaltResult (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (v : MachineState) : Prop :=
  Issued.Halt SignerLog.History.im v ∧
    Result z h m pk n (readOutput sub.sizes sub.layout .sign v)

theorem selected_result (typed : TypedSig y k sig)
    (lo : y.getMem 0x70000 = BitVec.ofNat 64 (salt z h n).val)
    (hi : y.getMem 0x70008 = BitVec.ofNat 64 ((salt z h n).val / 2^64))
    (pad : y.getMem 0x70010 = 0)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y := by
  obtain ⟨T,arr,halt,out⟩ := typed.halt h
  exact path_cont arr (.next ⟨halt,Result.of_pack out.symm (typed.salt lo hi pad) ok⟩)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer)
open Alias29.U2752.Verifier.Reference.Selected (Producer selected)
open Alias29.U2752.Verifier.Descriptors (profileIndex)
open Uniform2752.Digest (Accepted)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
def SelectedAt (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (y : MachineState) : Prop :=
  ∃ (a : Accepted) (s : MachineState) (r : ℕ)
    (g : Offer s y (profileIndex a) r h (salt z h n)),
    h (msg (salt z h n).val m) = a.val ∧ Producer (a := a) g pk

theorem selected_path {z T : MachineState} {h : Hash} {m : Message} {pk : PublicKey} {n : ℕ} :
    ∀ y, SelectedAt z h m pk n y → Arrived y h T →
      Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y := by
  rintro y ⟨a,s,r,g,reply,prod⟩ _
  obtain ⟨w,typed,lo,hi,pad,ok⟩ := selected (a := a) g reply prod
  exact selected_result (sig := w) typed lo hi pad ok
end

end Alias29.U2752.SignerLog.CapIssue
