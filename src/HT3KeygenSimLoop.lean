import HT3KeygenRound
import HT3MarksStart

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
section
open HT3Triple (Active price)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
variable {s t : MachineState} {f d k : Nat} {es : List Node} {x : Node}

def extraCycles (d k : Nat) :=
  if a : 13 ≤ d ∧ d < 22 then Fold.cycles ⟨d-13,by omega⟩ k else 0

def ordinary (d k : Nat) := 24 + extraCycles d k

private theorem select (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) :
    ∃ u, Steps Mode.keygen.image s (3 + Retained.extra d k) (3 + extraCycles d k) u ∧
      u.pc = Mode.keygen.header ∧ RegsPreserved Fold.changed s u ∧ Context u f d es ∧
      Packet u x (pair d k es) ∧ ∀ p, Outside .keygen p → u.getMem p = s.getMem p := by
  have r := a.ready
  obtain ⟨b,sb,pc,_,rb,mb⟩ := mark r.pc hf hd hk.le r.step r.stop r.ptr
  rw [if_neg hk.ne] at pc
  obtain ⟨u,bu,pu,ru,mu⟩ := select_run pc ((rb _ (by decide)).trans r.digit) hd
  have regs : RegsPreserved [.x20] s u := rb.trans ru (by decide) (by decide)
  have mem (p : Word) := (mu p).trans (mb p)
  have ctx := a.ctx.keep hd (regs _ (by decide)) (fun p _ => mem p)
  have node : NodeRegs u .x13 .x14 .x15 x :=
    ⟨(regs _ (by decide)).trans a.node.1,(regs _ (by decide)).trans a.node.2.1,
      (regs _ (by decide)).trans a.node.2.2⟩
  by_cases small : d < 13
  · rw [if_pos small] at pu
    simp only [Retained.extra,extraCycles,dif_neg (show ¬ (13 ≤ d ∧ d < 22) by omega)]
    exact ⟨u,sb.trans bu,pu,regs.mono (by decide),ctx,
      Packet.plain small node (ctx.pad small),fun p _ => mem p⟩
  · rw [if_neg small] at pu
    let i : Fin 9 := ⟨d-13,by omega⟩
    have ix : 13+i.val = d := by change 13+(d-13) = d; omega
    have limit : k < 42 := by unfold LeafMark.last at hk; split at hk <;> omega
    obtain ⟨v,uv,pv,load⟩ := Fold.select_pair i limit pu
      (by rw [ix,regs _ (by decide),r.digit]) ((regs _ (by decide)).trans r.step)
      ((regs _ (by decide)).trans r.ports.input) ((regs _ (by decide)).trans r.ends)
    simp only [Retained.extra,extraCycles,dif_pos (show 13 ≤ d ∧ d < 22 by omega)]
    refine ⟨v,(sb.trans bu).trans uv,pv,regs.trans load.regs (by decide) (by decide),
      ctx.keep hd (load.regs _ (by decide)) ?_,?_,?_⟩
    · intro p hp
      exact load.frame _ (by unfold Protected at hp; omega)
    · rw [← ix]
      exact Packet.absorb i limit load node (ix.symm ▸ ctx.ends)
    · intro p hp
      have := hp.1
      exact (load.frame p (by omega)).trans (mem p)

theorem round (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) :
    SimRun Mode.keygen.image s (hQuery (Top.stepQuery f d k es x)) (price d k)
      (fun t y c => Active t f d (k+1) es (chainNodeOf y) ∧
        RegsPreserved Fold.modified s t ∧
        (∀ p, Outside .keygen p → t.getMem p = s.getMem p) ∧
        c = ⟨price d k,ordinary d k + ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have r := a.ready
  obtain ⟨u,su,pc,ru,ctx,pkt,mu⟩ := select a hf hd hk
  have ports : Ports u := ⟨(ru _ (by decide)).trans r.ports.mode,
    (ru _ (by decide)).trans r.ports.input,(ru _ (by decide)).trans r.ports.len,
    (ru _ (by decide)).trans r.ports.output,(ru _ (by decide)).trans r.ports.radix⟩
  obtain ⟨v,uv,pv,op,p,valid,query,rv,mv⟩ := header_tree pc ports
  have st := (ru _ (by decide)).trans r.step
  have bound : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  have eq := query.trans (pkt.query ctx.baseReg st ctx.tree bound)
  have blocks : (Top.stepQuery f d k es x).blocks = 1 := by rw [← eq,query,mkQuery_blocks]
  have run := SimRun.steps_then (su.trans uv) (SimRun.of_hash op p.mode valid eq)
  rw [show price d k = 3 + Retained.extra d k + 7 + 1 + 11 by unfold price; omega]
  refine SimRun.then_steps_var run ?_
  rintro _ y _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  obtain ⟨t,vt,pt,step,value,rt,mt⟩ := answer_run pv p y
  have keep : RegsPreserved Fold.modified s t :=
    (ru.trans rv (by decide) (by decide) (c := Fold.changed)).trans rt (by decide) (by decide)
  refine ⟨11,14,t,le_rfl,vt,⟨⟨pt,⟨(keep _ (by decide)).trans r.ports.mode,
    (keep _ (by decide)).trans r.ports.input,(keep _ (by decide)).trans r.ports.len,
    (keep _ (by decide)).trans r.ports.output,(keep _ (by decide)).trans r.ports.radix⟩,
    (keep _ (by decide)).trans r.ends,?_,?_,(keep _ (by decide)).trans r.stop,?_⟩,
    ctx.keep hd ((rt _ (by decide)).trans (rv _ (by decide))) ?_,
    FoldRound.Represents.parts value⟩,keep,?_,?_⟩
  · rw [rt _ (by decide),rv _ (by decide),ru _ (by decide),r.digit]
  · rw [step,rv _ (by decide),st,BitVec.ofNat_add]
    rfl
  · intro eq
    contradiction
  · intro w hw
    unfold Protected at hw
    exact (mt _ (by omega)).trans (mv _ (by omega))
  · intro w hw
    have := hw.1
    exact (mt _ (by omega)).trans ((mv _ (by omega)).trans (mu w hw))
  · simp only [blocks,Nat.mul_one,ExecCost.add,ExecCost.mk.injEq,ordinary]
    exact ⟨trivial,by omega,trivial,trivial⟩
end
section
open HT3Triple (Active price)
variable {s t u : MachineState} {f d k n : Nat} {es : List Node} {x : Node}

private theorem finish (a : Active s f d (LeafMark.last d) es x)
    (hf : f < 412) (hd : d < 22) :
    ∃ t, Steps Mode.keygen.image s 10 13 t ∧ Complete .keygen s t f d ∧ End t d x := by
  obtain ⟨u,su,pc,_,ru,mu⟩ := mark a.ready.pc hf hd le_rfl
    a.ready.step a.ready.stop a.ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,pt,digit,rt,lo,mid,high,mt⟩ := endpoint pc
    ((ru _ (by decide)).trans a.ready.digit) hd ((ru _ (by decide)).trans a.ready.ends)
  exact ⟨t,su.trans ut,⟨pt,digit,by simp [Pointers],ru.trans rt (by decide) (by decide),
    lo.trans (rt _ (by decide)).symm,mid.trans (rt _ (by decide)).symm,
    high.trans (rt _ (by decide)).symm,
    fun p _ n0 n8 n16 => (mt p n0 n8 n16).trans (mu p)⟩,
    lo.trans ((ru _ (by decide)).trans a.node.1),
    mid.trans ((ru _ (by decide)).trans a.node.2.1),
    high.trans ((ru _ (by decide)).trans a.node.2.2)⟩

private theorem prepend {xs : List Node} (ne : xs ≠ []) (last : End t d (xs.getLastD 0)) :
    End t d ((x :: xs).getLastD 0) := by
  cases xs with
  | nil => exact (ne rfl).elim
  | cons => exact last

private theorem suffix (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (stop : k+n = LeafMark.last d) :
    SimRun Mode.keygen.image s (Top.chain f d es k n x) (Fold.total (price d) k n + 10)
      (fun t xs c => Complete .keygen s t f d ∧ xs ≠ [] ∧ End t d (xs.getLastD 0) ∧
        c = ⟨Fold.total (price d) k n + 10,
          Fold.total (ordinary d) k n + 13 + n * ORACLE_QUERY_RISCV_CYCLES,n,n⟩) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,st,done,last⟩ := finish a hf hd
    rw [Top.chain]
    refine (SimRun.of_steps_val [x] st).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨done,by simp,last,by simp [Fold.total]⟩
  | succ n ih =>
    rw [Top.chain,Fold.total.eq_2,Nat.add_assoc _ _ 10]
    refine SimRun.bind_flat (round a hf hd (by omega)) ?_
    rintro u y _ ⟨next,regs,mem,rfl⟩ _
    have tail := (ih next (by omega)).map (fun xs => x :: xs)
    rw [map_eq_bind_pure_comp] at tail
    refine tail.conseq le_rfl ?_
    rintro t _ _ ⟨xs,⟨done,ne,last,rfl⟩,rfl⟩ _
    refine ⟨⟨done.pc,done.digit,done.ptr,fun r hr => (done.regs r hr).trans (regs r hr),
      done.lo,done.mid,done.hi,fun p hp a b c => (done.frame p hp a b c).trans (mem p hp)⟩,
      by simp,prepend ne last,?_⟩
    simp only [ExecCost.add,ExecCost.mk.injEq,Fold.total.eq_2,Nat.succ_mul]
    exact ⟨trivial,by omega,by omega,by omega⟩

private theorem prices : ∀ i : Fin 22,
    Fold.total (price i.val) 0 (LeafMark.last i.val) + 10 = (chainPrice .keygen i).1 ∧
    Fold.total (ordinary i.val) 0 (LeafMark.last i.val) + 13 = (chainPrice .keygen i).2 := by
  decide +kernel

theorem chain (a : Active s f d 0 es x) (hf : f < 412) (hd : d < 22) :
    SimRun Mode.keygen.image s (Top.chain f d es 0 (Top.width d - 1) x)
      (LeafAll.instr .keygen d)
      (fun t xs c => Complete .keygen s t f d ∧ End t d (xs.getLastD 0) ∧
        c = ⟨LeafAll.instr .keygen d,
          LeafAll.ordinary .keygen d + LeafAll.calls d * ORACLE_QUERY_RISCV_CYCLES,
          LeafAll.calls d,LeafAll.calls d⟩) := by
  have run := suffix a hf hd (Nat.zero_add _)
  obtain ⟨steps,cycles⟩ := prices ⟨d,hd⟩
  dsimp only at steps cycles
  rw [steps,cycles] at run
  rw [← Signer.HT3Disclose.last_eq,LeafAll.instr,LeafAll.ordinary,dif_pos hd,dif_pos hd]
  exact run.conseq le_rfl fun _ _ _ h _ => ⟨h.1,h.2.2⟩
end
section
open LeafAll (AtChain loopRegs OutsideLoop)
variable {s t u : MachineState} {f d n X : Nat} {es : List Node} {x : Node}

private theorem activate (a : Inputs s f n X) (pos : AtChain .keygen s f n d)
    (hd : d < 22) (ends : Ends s d es)
    (setup : LeafPoly.ChainExit s t (LeafAll.signed .keygen) n) (ready : Ready .keygen t f d 0) :
    HT3Triple.Active t f d 0 es (startOf (coefsOf n X) f d) := by
  refine ⟨ready,⟨setup.hdr.trans (header_eq a.bound hd a.leaf pos.digit),
    (setup.frame _ (by unfold LeafPoly.OutsidePacket; decide)).trans a.tree,
    fun _ => setup.pad,ends.keep hd.le ?_⟩,?_⟩
  · intro p lo _
    exact setup.frame _ (.inr (by omega))
  · have hx : L_MAX * (f%12) + d + 1 < 2^32 := by unfold L_MAX; omega
    have point : LeafPoly.evalPoint s = BitVec.ofNat 64 (L_MAX * (f%12) + d + 1) := by
      rw [LeafPoly.evalPoint,a.offset,pos.digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul]
      rfl
    have eq := (setup.values a.small a.table pos.ports.radix hx point).2
    simp only [LeafPoly.acc,LeafPoly.encode,Prod.mk.injEq] at eq
    exact nodeRegs_nat (polyAt_lt _ _) eq

private def Kept (s u : MachineState) (d : Nat) :=
  ∀ p, Outside .keygen p → (p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) →
    u.getMem p = s.getMem p

private theorem keep (hd : d < 22)
    (setup : LeafPoly.ChainExit s t (LeafAll.signed .keygen) n)
    (done : Complete .keygen t u f d) : Kept s u d := by
  intro p hp far
  have addr := endpoint_nat hd
  have avoid (w : Word) (hw : w.toNat ≤ 16) : p ≠ endpointAddr d + w := by
    apply ne_of_apply_ne BitVec.toNat
    rw [BitVec.toNat_add,addr,Nat.mod_eq_of_lt (by omega)]
    omega
  have out := hp.1
  exact (done.frame p hp (ne_of_apply_ne BitVec.toNat (by omega)) (avoid 8 (by decide))
    (avoid 16 (by decide))).trans (setup.frame _ (by unfold LeafPoly.OutsidePacket; omega))

private theorem extend (ends : Ends s d es) (hd : d < 22) (mem : Kept s u d)
    (last : End u d x) : Ends u (d+1) (es ++ [x]) := by
  have prior : Ends u d es := by
    apply ends.keep hd.le
    intro p lo hi
    exact mem p ⟨.inr (.inl (by omega)),by simp⟩ (.inl hi)
  refine ⟨by rw [List.length_append,prior.length]; rfl,?_⟩
  intro j hj
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : j < d
  · rw [List.getElem?_append_left (by rw [prior.length]; exact lt)]
    rw [← List.getD_eq_getElem?_getD]
    exact prior.get j lt
  · have : j = d := by omega
    subst j
    rw [List.getElem?_append_right (by rw [prior.length]),prior.length,Nat.sub_self]
    exact last

private theorem next_inputs (a : Inputs s f n X) (regs : RegsPreserved loopRegs s u)
    (mem : Kept s u d) : Inputs u f n X := by
  refine ⟨a.bound,a.small,(regs _ (by decide)).trans a.leaf,
    (regs _ (by decide)).trans a.offset,
    (mem 0x2008 (by unfold Outside; decide)
      (.inl (by change 0x2008 < 0x6000 + 24*d; omega))).trans a.tree,?_⟩
  have table (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x6000) :
      u.getMem p = s.getMem p :=
    mem p ⟨.inr (.inl (by omega)),by simp⟩ (.inl (by omega))
  intro i hi
  have := a.small
  obtain ⟨c0,c1,c2⟩ := LeafPoly.coeff_offsets (i := i) (by omega)
  rw [← a.table i hi,LeafPoly.words,LeafPoly.words,table,table,table] <;> omega

def chainCost (n d : Nat) : ExecCost :=
  ⟨22 + 46*n + LeafAll.instr .keygen d,
    25 + 67*n + (LeafAll.ordinary .keygen d + LeafAll.calls d * ORACLE_QUERY_RISCV_CYCLES),
    LeafAll.calls d,LeafAll.calls d⟩

theorem one (a : Inputs s f n X) (pos : AtChain .keygen s f n d) (hn : 0 < n)
    (hd : d < 22) (ends : Ends s d es) :
    SimRun Mode.keygen.image s
      (Top.chain f d es 0 (Top.width d - 1) (startOf (coefsOf n X) f d))
      (chainCost n d).steps
      (fun u xs c => AtChain .keygen u f n (d+1) ∧ Inputs u f n X ∧
        Ends u (d+1) (es ++ [xs.getLastD 0]) ∧ RegsPreserved loopRegs s u ∧
        (∀ p, OutsideLoop .keygen p → u.getMem p = s.getMem p) ∧ c = chainCost n d) := by
  obtain ⟨t,st,setup,ready⟩ := LeafAll.prepare pos hd hn a.small
  have active := activate a pos hd ends setup ready
  refine (SimRun.steps_then st (chain active a.bound hd)).conseq le_rfl ?_
  rintro u xs _ ⟨_,⟨done,last,rfl⟩,_,rfl⟩ _
  have regs : RegsPreserved loopRegs s u := setup.regs.trans done.regs (by decide) (by decide)
  have mem := keep hd setup done
  refine ⟨⟨done.pc,⟨(regs _ (by decide)).trans pos.ports.mode,
    (regs _ (by decide)).trans pos.ports.input,(regs _ (by decide)).trans pos.ports.len,
    (regs _ (by decide)).trans pos.ports.output,(regs _ (by decide)).trans pos.ports.radix⟩,
    (regs _ (by decide)).trans pos.top,(regs _ (by decide)).trans pos.ends,
    done.digit,done.ptr⟩,next_inputs a regs mem,extend ends hd mem last,regs,?_,?_⟩
  · intro p hp
    have := hp.2
    exact mem p hp.1 (by omega)
  · simp only [ExecCost.add,chainCost,Nat.zero_add]
end
section
open LeafAll (AtChain loopRegs OutsideLoop chainSteps chainCycles calls)
variable {s : MachineState} {f d n X k : Nat} {es : List Node}

private def loopCost (n d k : Nat) : ExecCost :=
  ⟨chainSteps .keygen n d k,chainCycles .keygen n d k,
    Fold.total calls d k,Fold.total calls d k⟩

private theorem succ_cost (n d k : Nat) :
    (chainCost n d).add (loopCost n (d+1) k) = loopCost n d (k+1) := by
  rw [loopCost,loopCost,chainCost,ExecCost.add,ExecCost.mk.injEq]
  simp only [chainSteps,chainCycles,Fold.total.eq_2,Nat.mul_succ,
    Nat.add_mul _ _ ORACLE_QUERY_RISCV_CYCLES]
  exact ⟨by omega,by omega,trivial,trivial⟩

private theorem walk (a : Inputs s f n X) (pos : AtChain .keygen s f n d)
    (hn : 0 < n) (ends : Ends s d es) (stop : d+k = 22) :
    SimRun Mode.keygen.image s (Top.chains f (coefsOf n X) k d es) (loopCost n d k).steps
      (fun t ys c => AtChain .keygen t f n 22 ∧ Ends t 22 (es ++ Top.endpoints ys) ∧
        RegsPreserved loopRegs s t ∧ (∀ p, OutsideLoop .keygen p → t.getMem p = s.getMem p) ∧
        c = loopCost n d k) := by
  induction k generalizing s d es with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    rw [Top.chains]
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨pos,?_,.refl _ _,fun _ _ => rfl,?_⟩
    · simpa [Top.endpoints] using ends
    · simp [loopCost,chainSteps,chainCycles,Fold.total]
  | succ k ih =>
    have hd : d < 22 := by omega
    rw [Top.chains,← succ_cost]
    refine SimRun.bind_flat (m₂ := (loopCost n (d+1) k).steps) (one a pos hn hd ends) ?_
    rintro u xs _ ⟨next,input,more,regs,mem,rfl⟩ _
    have tail := (ih input next more (by omega)).map (fun ys => xs :: ys)
    rw [map_eq_bind_pure_comp] at tail
    refine tail.conseq le_rfl ?_
    rintro t _ _ ⟨ys,⟨exit,all,rt,mt,rfl⟩,rfl⟩ _
    rw [List.append_assoc] at all
    exact ⟨exit,all,fun r hr => (rt r hr).trans (regs r hr),
      fun p hp => (mt p hp).trans (mem p hp),rfl⟩

theorem chains (a : Inputs s f n X) (pos : AtChain .keygen s f n 0) (hn : 0 < n) :
    SimRun Mode.keygen.image s (Top.leafMarks f (coefsOf n X))
      ((22 + 46*n)*22 + LeafAll.instructions .keygen)
      (fun t lf c => AtChain .keygen t f n 22 ∧ Ends t 22 (Top.endpoints lf) ∧
        RegsPreserved loopRegs s t ∧ (∀ p, OutsideLoop .keygen p → t.getMem p = s.getMem p) ∧
        c = ⟨(22 + 46*n)*22 + LeafAll.instructions .keygen,
          (25 + 67*n)*22 + LeafAll.residual .keygen + 923*ORACLE_QUERY_RISCV_CYCLES,923,923⟩) := by
  have run := walk (es := []) (k := 22) a pos hn ⟨rfl,by simp⟩ rfl
  obtain ⟨i,o,b⟩ := LeafAll.chain_prices .keygen
  rw [loopCost,chainSteps,chainCycles,i,o,b] at run
  exact run
end
#print axioms chains
end Alias29.U2752.Keygen.LeafSim
