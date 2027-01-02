import SignLogFloorSpan2752
import SignMenuRoutePath
import SignLogRingClear2752

/-! Count the same three HASH sites and follow the same counters as
SignLogRingCalls through SignLogRingRows. Keep the request count through
pc 218, before the owner walk. See SignLogCapFloor2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge.Floor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (window verified short_run)
open Alias29.U2752.SignFloor (Span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

variable {s t : MachineState} {d j i n c : Nat}

theorem silent (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) :
    Span h s t 0 :=
  Span.steps h (short_run h run low (by omega) lim).1

theorem single (h : Hash) (op : fetch Signer.image s = some (.base .ECALL))
    (port : Port s) (here : SignerLog.Direct.inside window s.pc) :
    Span h s (answer h s) 1 := by
  have same := (SignerLog.Direct.fetched verified here op).1
  have valid : hashArgumentsValid s = true := by
    rw [hashArgumentsValid,port.input,port.len,port.output]
    decide
  exact Span.hash (q := hashInput s) h ⟨same,port.mode,valid,rfl⟩

theorem seed_call (hp : s.pc = pc 94) (p : Port s) (h : Hash) :
    ∃ t, Span h s t 1 ∧ Called s t (s.getReg .x4 + w (256*35)) := by
  have ok : seed.res.obligs s := by
    simp only [Result.obligs,seed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := seed.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound seed (here 94 20 (by decide)) s hp ok
  have b := single h (symRun_ecall seed (here 94 20 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 113) = true
    decide)
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readSeed (here 114 5 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readSeed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have before := silent (n := 19) (c := 19) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide)
  have after := silent (n := 5) (c := 5) h c
    (by change 0x6a8c ≤ (pc 114).toNat; decide)
    (by change (pc 114).toNat ≤ 0x6cf8; decide) (by decide)
  exact ⟨_,(before.trans b).trans after,(seed_exact hp p h).2.1⟩

theorem pair_call (hp : s.pc = pc 136) (p : Port s) (h : Hash) :
    ∃ t, Span h s t 1 ∧ Called s t (s.getReg .x28) := by
  have ok : pair.res.obligs s := by
    simp only [Result.obligs,pair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := pair.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound pair (here 136 22 (by decide)) s hp ok
  have b := single h (symRun_ecall pair (here 136 22 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 157) = true
    decide)
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readPair (here 158 10 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have before := silent (n := 21) (c := 21) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide)
  have after := silent (n := 10) (c := 13) h c
    (by change 0x6a8c ≤ (pc 158).toNat; decide)
    (by change (pc 158).toNat ≤ 0x6cf8; decide) (by decide)
  exact ⟨_,(before.trans b).trans after,(pair_exact hp p h).2.1⟩

theorem link_call (hp : s.pc = pc 168) (p : Port s) (h : Hash) :
    ∃ t, Span h s t 1 ∧ Called s t (s.getReg .x28 - 256) := by
  have ok : link.res.obligs s := by
    simp only [Result.obligs,link.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := link.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound link (here 168 15 (by decide)) s hp ok
  have b := single h (symRun_ecall link (here 168 15 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 182) = true
    decide)
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readLink (here 183 10 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readLink.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have before := silent (n := 14) (c := 14) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide)
  have after := silent (n := 10) (c := 13) h c
    (by change 0x6a8c ≤ (pc 183).toNat; decide)
    (by change (pc 183).toNat ≤ 0x6cf8; decide) (by decide)
  exact ⟨_,(before.trans b).trans after,(link_exact hp p h).2.1⟩

private theorem path (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4 ∧ t.pc = pc 197 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpPath (here 193 1 (by decide)) s hp True.intro
  let u := cmpPath.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x29) then pc 197 else pc 194 := rfl
  split at p
  · exact ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have room : Room (u.getReg .x30) := slot
    have d := symRun_sound putPath (here 194 3 (by decide)) u p (by
      simp only [Result.obligs,putPath.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl⟩
    · intro r _; cases r <;> rfl
    · intro z hz
      change (putPath.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putPath.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval] at hz <;> exact room.excluded _ (by decide) hz

private theorem guard (hp : s.pc = pc 197) :
    ∃ t k, Steps image s k k t ∧ k ≤ 5 ∧ t.pc = pc 202 ∧ Hold s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x28 := by
  have a := symRun_sound cmpGuard (here 197 1 (by decide)) s hp True.intro
  let u := cmpGuard.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x31) then pc 202 else pc 198 := rfl
  split at p
  · exact ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  · have d := symRun_sound putGuard (here 198 4 (by decide)) u p True.intro
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl⟩
    · intro r hr; cases r <;> first | exact absurd hr (by decide) | rfl
    · intro z hz
      change (putGuard.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putGuard.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval] at hz <;> exact absurd hz (by decide)

theorem chain (h : Hash) (hp : s.pc = pc 193) (p : Port s) (slot : Room (s.getReg .x30))
    {base n : Nat} (fit : base + 256*n < 2^64)
    (x : s.getReg .x4 = w base) (y : s.getReg .x28 = w (base + 256*n)) :
    ∃ t, Span h s t n ∧ t.pc = pc 203 ∧ Hold s t := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u,i,a,li,pu,au,xu,yu⟩ := path hp slot
    obtain ⟨v,j,d,lj,pv,av,xv,yv⟩ := guard pu
    have e := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
    let z := cmpLoop.res.toState v
    have hold : Hold s z := (au.trans av).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
    have run : Span h s z 0 := by
      have endStep : Steps image v 1 1 z := e
      exact (silent h ((a.trans d).trans endStep) (by rw [hp]; decide)
        (by rw [hp]; decide) (by omega))
    have zx : z.getReg .x4 = w base := xv.trans (xu.trans x)
    have zy : z.getReg .x28 = w (base + 256*n) := yv.trans (yu.trans y)
    have next : z.pc = if 0 < n then pc 168 else pc 203 := by
      change (if (z.getReg .x4).ult (z.getReg .x28) then pc 168 else pc 203) = _
      rw [zx,zy,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    cases n with
    | zero => exact ⟨_,run,next.trans (if_neg (by decide)),hold⟩
    | succ n =>
      obtain ⟨r,b,ar⟩ := link_call (next.trans (if_pos (by omega))) (hold.port p) h
      have hr := hold.trans ar.toHold
      have yr : r.getReg .x28 = w (base + 256*n) := by
        rw [ar.tag,zy]
        change w _ - w 256 = _
        rw [w,w,bv_ofNat_sub (by omega) fit]
        congr 1
      have room : Room (r.getReg .x30) := by rw [hr.reg _ (by decide)]; exact slot
      obtain ⟨t,c,pt,ht⟩ := ih n (by omega) ar.next (hr.port p) room (by omega)
        (ar.base.trans zx) yr
      have path := (run.trans b).trans c
      rw [show 0+1+n = n+1 by omega] at path
      exact ⟨_,path,pt,hr.trans ht⟩

theorem body (h : Hash) (hp : s.pc = pc 91) (p : Port s) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) (slot : Room (s.getReg .x30))
    {i base n : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i)
    (start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = w base)
    (fit : base+256*n < 2^64)
    (choice : if s.getReg .x31 = 0 then s.getReg .x24 = w (256*n) else n = 35) :
    ∃ t, Span h s t (1+n) ∧ t.pc = pc 203 ∧ Hold s t := by
  have a := symRun_sound enter (here 91 3 (by decide)) s hp True.intro
  let u := enter.res.toState s
  have beginRun := silent (n := 3) h a (by rw [hp]; decide) (by rw [hp]; decide) (by decide)
  have au : Hold s u := ⟨SymState.regsPreserved rfl _ _, fun _ _ => rfl⟩
  have pu : u.pc = if (s.getReg .x31 == 0) then pc 119 else pc 94 := rfl
  have xu : u.getReg .x4 = w base := start
  have firstCall : ∃ v, Span h s v 1 ∧ Hold s v ∧ v.pc = pc 193 ∧
      v.getReg .x4 = w base ∧ v.getReg .x28 = w (base+256*n) := by
    simp only [beq_iff_eq] at pu
    split at choice
    next z =>
      obtain ⟨v,k,d,lim,pv,xv,yv,av⟩ := LogCharge.children (pu.trans (if_pos z)) m src hi ix
      obtain ⟨t,b,bt⟩ := pair_call pv (av.port (au.port p)) h
      have load := silent h d (by rw [pu,if_pos z]; decide)
        (by rw [pu,if_pos z]; decide) (by omega)
      refine ⟨_,((beginRun.trans load).trans b),(au.trans av).trans bt.toHold,bt.next,
        bt.base.trans (xv.trans xu),?_⟩
      rw [bt.tag,yv,xu]
      change w base + s.getReg .x24 = _
      rw [choice,w_add]
    next z =>
      obtain ⟨v,b,bv⟩ := seed_call (pu.trans (if_neg z)) (au.port p) h
      refine ⟨_,(beginRun.trans b),au.trans bv.toHold,bv.next,bv.base.trans xu,?_⟩
      rw [bv.tag,xu,w_add,choice]
  obtain ⟨v,b,g,pv,xv,yv⟩ := firstCall
  have ok : Room (v.getReg .x30) := by rw [g.reg _ (by decide)]; exact slot
  obtain ⟨t,c,pt,f⟩ := chain h pv (g.port p) ok fit xv yv
  exact ⟨_,(b.trans c),pt,g.trans f⟩

theorem column (h : Hash) (hp : s.pc = pc 91) (r : Site d j i n s)
    (hj : j ≤ 45) (hi : i < width d j) :
    ∃ t, Span h s t (1+n) ∧ t.pc = (if i+1 < width d j then pc 91 else pc 209) ∧
      Site d j (i+1) n t ∧ Frame s t := by
  have sm : i < 2049 := lt_of_lt_of_le hi (width_max d j)
  have src : Buffer (s.getReg .x19) := by rw [r.src]; exact buffer_ok _
  have ok : Room (s.getReg .x30) := by
    rw [r.path]
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  have start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 =
      w (i*2^14 + (j*2^26 + 256)) := by rw [r.index,r.base,factor,w_shl,w_add]
  obtain ⟨u,a,pu,f⟩ := body h hp r.port r.limit src ok sm r.index start
    (n:=n) (by have := r.bound; omega) r.choice
  obtain ⟨t,b,pt,g,mem,_⟩ := commit pu (r.keep f) hi
  have endRun := silent h b (by rw [pu]; decide) (by rw [pu]; decide) (by decide)
  exact ⟨t,(a.trans endRun),pt,g,f.mem.trans mem⟩

theorem columns (h : Hash) (hj : j ≤ 45) (r : Site d j i n s)
    (hp : s.pc = if i < width d j then pc 91 else pc 209) (k : Nat)
    (endAt : i+k = width d j) :
    ∃ t, Span h s t (k*(1+n)) ∧ t.pc = pc 209 ∧ Site d j (width d j) n t ∧ Frame s t := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst i
    rw [if_neg (by omega)] at hp
    simp only [Nat.zero_mul]
    have idRun := Span.refl h s
    exact ⟨_,idRun,hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    have lt : i < width d j := by omega
    obtain ⟨u,a,pu,f,mem⟩ := column h (hp.trans (if_pos lt)) r hj lt
    obtain ⟨t,b,pt,g,out⟩ := ih f pu (by omega)
    rw [Nat.succ_mul,Nat.add_comm (k*(1+n))]
    exact ⟨_,a.trans b,pt,g,mem.trans out⟩

theorem row (h : Hash) (hp : s.pc = pc 63) (hj : j < 45) (r : Start d (j+1) s) :
    let b := width d (j+1) * (1+degree s (j+1))
    ∃ t, Span h s t b ∧
      t.pc = (if 2 ≤ j then pc 63 else pc 218) ∧ Start d j t ∧ Frame s t := by
  intro b
  obtain ⟨u,k,a,bound,pu,ru,mem⟩ := LogCharge.setup hp r (by omega)
  obtain ⟨v,body,pv,rv,f⟩ := columns h (by omega) ru
    (pu.trans (if_pos (width_pos _ _)).symm) (width d (j+1)) (Nat.zero_add _)
  obtain ⟨t,c,pt,rt,out⟩ := finish pv hj rv
  have g : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  have q : Frame v t := fun _ _ => by rw [MachineState.getMem,out]; rfl
  have first := silent h a (by rw [hp]; decide) (by rw [hp]; decide) (by omega)
  have last := silent h c (by rw [pv]; decide) (by rw [pv]; decide) (by decide)
  have run := (first.trans body).trans last
  rw [Nat.zero_add,Nat.add_zero] at run
  exact ⟨t,run,pt,rt,(g.trans f).trans q⟩

theorem counted_descend (h : Hash) (k : Nat) (hk : k ≤ 44) (r : Start d (k+1) s)
    (hp : s.pc = if 2 ≤ k+1 then pc 63 else pc 218) :
    ∃ t, Span h s t (blocks s d k) ∧
      t.pc = pc 218 ∧ Start d 1 t ∧ Frame s t := by
  induction k generalizing s with
  | zero =>
    rw [if_neg (by decide)] at hp
    have idRun := Span.refl h s
    exact ⟨s,idRun,hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,a,pu,ru,f⟩ := row h (hp.trans (if_pos (by omega))) (by omega) r
    obtain ⟨t,b,pt,rt,g⟩ := ih (by omega) ru pu
    rw [f.blocks_eq k (by omega)] at b
    rw [blocks]
    exact ⟨t,a.trans b,pt,rt,f.trans g⟩


open Uniform2754.Calls (exactCosts)
open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run)
open Attached.Route (Ring height)
open Uniform2752.Digest (Place)
attribute [local irreducible] price

theorem fill {p : Place} {A : Word → Prop} {old dec : MachineState} {k : Nat}
    (ring : Ring A old dec p n k s) (h : Hash) : ∃ t, Span h s t 780143 := by
  let dep := (height p).value.toNat
  have lo : 4 ≤ dep := by unfold dep; cases height p <;> decide
  have hi : dep ≤ 6 := by unfold dep; cases height p <;> decide
  obtain ⟨v,r,pre⟩ := metadata_run ring.pc h
  have start := initial pre.data ring.base (congrArg BitVec.toNat ring.height) lo hi
  obtain ⟨t,rows,_⟩ := counted_descend h 44 (by decide) start pre.data.entry
  rw [blocks_price pre.data ring.parameters.caps 44 le_rfl] at rows
  have small : 780143 ≤ price dep 44 := by
    obtain ⟨a,b,c⟩ := prices
    obtain ⟨x,y,z,_⟩ := exactCosts
    rcases (show dep = 4 ∨ dep = 5 ∨ dep = 6 by omega) with e | e | e <;> rw [e] <;> omega
  have paid := (Span.steps h pre.steps).trans (rows.weaken small)
  exact ⟨t,paid⟩

#print axioms silent
#print axioms single
#print axioms seed_call
#print axioms pair_call
#print axioms link_call
#print axioms path
#print axioms guard
#print axioms chain
#print axioms body
#print axioms column
#print axioms columns
#print axioms row
#print axioms counted_descend
#print axioms fill
end Alias29.U2752.Signer.Scan.RingRows.LogCharge.Floor
