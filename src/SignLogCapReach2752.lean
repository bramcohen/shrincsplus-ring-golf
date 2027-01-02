import SignLogCapResumed2752
import TopSeekPartner

namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open Signer.Scan.Stores
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open SignerLog.Scan.OfferWire (FieldsAt)
variable {s t u w : MachineState} {ps : List Word} {d : Word} {p : Place}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool} {h : Hash}
    {l : Tree} {reply : BitVec 256}

private theorem more (zero : u.getReg .x7 = 0) (done : Done l u t reply)
    (resume : Resume l u t) : count t ≠ 0 := by
  have seek := (owner_back zero done resume).pc
  have no (r : Word) (e : OwnerOffer.Callback.Back l t r) : False := by
    have eq := e.1.symm.trans seek
    cases l <;> exact absurd eq (by decide)
  rw [done.debit]
  cases done.exit with
  | stop _ e => exact False.elim (no _ e)
  | last _ _ e => exact False.elim (no _ e)
  | resume _ positive _ => exact positive
  | veto _ _ e => exact False.elim (no _ e)
  | select _ _ e _ => exact False.elim (no _ e)

private theorem fields (a : FieldsAt u p)
    (fixed : ∀ q : Word, q.toNat < 0x18f8 → w.getMem q = u.getMem q) : FieldsAt w p := by
  constructor
  · rw [fixed _ (by decide)]
    exact a.pos
  · intro i
    rw [fixed _ (by fin_cases i <;> decide)]
    exact a.digitAt i

private theorem entries {E : Word → Prop} (all : ∀ q ∈ ps, E q) :
    ∀ q ∈ ps.tail, E q := by
  cases ps with
  | nil => exact all
  | cons a as => exact fun q hq => all q (List.mem_cons_of_mem a hq)

theorem AtScan.owner_frame {c : Fin (newCT 0)}
    (a : AtScan (.owner l) s b y ps d (x::xs)) (f : OwnerFrame l p c s ps)
    (ptr : s.getReg .x20 = source s)
    (go : Routed (.owner l) s u b y x ps d xs) (done : Done l u t reply)
    (resume : Resume l u t) (get : Reload t w) : OwnerFrame l p c w ps.tail := by
  have zero := (go.regs .x7 (by decide)).trans a.row.lazy
  have back := owner_back zero done resume
  have keep := go.owner f
  have same := go.same back a.row a.zone
  have low (q : Word) (hq : q.toNat < 0x18f8) : w.getMem q = u.getMem q := by
    refine (congrFun get.mem q).trans (done.frame _ ?_ ?_)
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hq (by decide)
    · rintro rfl
      exact absurd hq (by decide)
  have debit : count w = count t := by
    unfold count MachineState.getWord32 MachineState.getMem
    rw [get.mem]
  have link : t.getMem 0x100000 = u.getMem 0x100000 := by
    apply done.frame
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      decide
    · decide
  refine ⟨get.node.trans (same.node.trans f.node),(get.regs .x3 (by decide)).trans resume.ctrl,
    (get.regs .x2 (by decide)).trans done.base,(congrFun get.mem _).trans (link.trans keep.ready.link),
    ?_,fields keep.fields low,?_,?_,?_,entries f.others,?_⟩
  · intro k hk j hj
    rw [MachineState.getMem,get.mem]
    exact done.table keep.ready.table k hk j hj
  · rw [low _ (by decide)]
    exact keep.carry
  · rw [debit]
    exact more zero done resume
  · have addr : w.getReg .x20 = source t := get.current
    rw [addr,same.address,← ptr]
    exact f.current
  · exact (get.regs .x26 (by decide)).trans
      (back.twins.trans ((go.regs .x26 (by decide)).trans f.twins))

theorem AtScan.lower_frame {layer : Layer} {c : Fin (newCT (parent layer).idx)}
    (a : AtScan (.lower layer) s b y ps d (x::xs)) (f : LowerFrame layer p c s ps)
    (go : Routed (.lower layer) s u b y x ps d xs) (resume : Again h layer u t)
    (get : Reload t w) : LowerFrame layer p c w ps.tail := by
  have back := lower_back ((go.regs .x7 (by decide)).trans a.row.lazy) resume
  have same := go.same back a.row a.zone
  obtain ⟨_,carry,coords⟩ := go.lower_fields f
  have low (q : Word) (hq : q.toNat < 0x18f8) : w.getMem q = u.getMem q := by
    refine (congrFun get.mem q).trans (resume.done.frame _ ?_ ?_)
    · unfold UpperOffer.Callback.Away UpperOffer.Outside UpperOffer.Callback.Unchanged
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hq (by decide)
    · rintro rfl
      exact absurd hq (by decide)
  refine ⟨get.node.trans (same.node.trans f.node),fields coords low,?_,entries f.others,?_⟩
  · rw [low _ (by decide)]
    exact carry
  · exact (get.regs .x26 (by decide)).trans
      (back.twins.trans ((go.regs .x26 (by decide)).trans f.twins))
end

section
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open SignerLog (image)
open SignerLog.Scan.Offers (Arrives)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
inductive Reach (z : Site) (r : MachineState → MachineState → Prop) (b : Bool)
    (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word) (xs : List RowLabel) :
    MachineState → List Word → List RowLabel → Prop where
  | initial : Reach z r b y d start ps xs start ps xs
  | next {w u v t qs x ys} (prev : Reach z r b y d start ps xs w qs (x::ys))
      (scan : AtScan z w b y qs d (x::ys)) (go : Routed z w u b y x qs d ys)
      (resume : r u v) (get : Reload v t) (pc : t.pc = z.callPC) :
      Reach z r b y d start ps xs t qs.tail ys

variable {h : Hash} {p : Place} {b : Bool} {y : RowLabel} {d : Word}
    {start : MachineState} {ps : List Word} {xs : List RowLabel}

section Lower
variable {l : Layer} {c : Fin (newCT (parent l).idx)}

def LowerBlock (h : Hash) (l : Layer) (p : Place) (c : Fin (newCT (parent l).idx))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (s : MachineState) (ys : List RowLabel) : Prop :=
  ∃ w qs, Arrives h l s w ∧ Reach (.lower l) (Again h l) b y d start ps xs w qs ys ∧
    AtScan (.lower l) w b y qs d ys ∧ LowerFrame l p c w qs

theorem lower_block :
    LowerSeek h l p c b y (LowerBlock h l p c b y d start ps xs) := by
  intro s x ys init
  obtain ⟨w,qs,path,seen,a,f⟩ := init
  refine ⟨w,qs,d,path,f,a.loaded,?_⟩
  intro u go v resume _ _ _ _ _ _
  obtain ⟨zone,live⟩ := a.lower f go resume
  obtain ⟨t,pre,get,scan⟩ := live.scan zone h
  exact ⟨t,qs.tail,⟨19,pre⟩,seen.next a go resume get scan.loaded.pc,scan,
    a.lower_frame f go resume get⟩

theorem lower_start {s : MachineState} (path : Arrives h l s start)
    (a : AtScan (.lower l) start b y ps d xs) (f : LowerFrame l p c start ps) :
    LowerBlock h l p c b y d start ps xs s xs :=
  ⟨start,ps,path,.initial,a,f⟩

end Lower

section Owner
variable {l : Tree} {c : Fin (newCT 0)} {reserve : ℕ} {J : MachineState → Prop}

def resumed (h : Hash) (l : Tree) (u v : MachineState) :=
  Done l u v (h (query u)) ∧ Resume l u v

def OwnerBlock (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (reserve : ℕ) (s : MachineState × ℕ) (ys : List RowLabel) : Prop :=
  ∃ w qs n, Prefix image h ownerStop s.1 w n ∧ n + 38*ys.length + reserve ≤ s.2 ∧
    pad w = pad s.1 ∧ slots w = slots s.1 ∧
    Reach (.owner l) (resumed h l) b y d start ps xs w qs ys ∧
    AtScan (.owner l) w b y qs d ys ∧ OwnerFrame l p c w qs ∧ w.getReg .x20 = source w

def Selects (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (b : Bool) (y : RowLabel) (d : Word) (start : MachineState) (ps : List Word)
    (xs : List RowLabel) (J : MachineState → Prop) : Prop :=
  ∀ w qs x ys, Reach (.owner l) (resumed h l) b y d start ps xs w qs (x::ys) →
    AtScan (.owner l) w b y qs d (x::ys) → OwnerFrame l p c w qs →
    ∀ u, Routed (.owner l) w u b y x qs d ys → OwnerKept l p c w u → J u

theorem owner_block (select : Selects h l p c b y d start ps xs J) :
    OwnerSeek h l p c J b y (OwnerBlock h l p c b y d start ps xs reserve) := by
  intro s x ys init
  obtain ⟨w,qs,n,path,budget,refusals,credit,seen,a,f,ptr⟩ := init
  rw [List.length_cons] at budget
  refine ⟨w,qs,d,n,19+38*ys.length+reserve,path,by omega,refusals,credit,f,a.loaded,?_⟩
  intro u go kept
  refine ⟨select w qs x ys seen a f u go kept,?_⟩
  intro v done resume _ _ _ _ _ _
  obtain ⟨zone,live⟩ := a.owner f go done resume
  obtain ⟨t,pre,get,scan⟩ := live.scan zone h
  have addr : t.getReg .x20 = source v := get.current
  refine ⟨t,qs.tail,19,pre,le_rfl,?_,?_,seen.next a go ⟨done,resume⟩ get scan.loaded.pc,
    scan,a.owner_frame f ptr go done resume get,addr.trans get.same.address.symm⟩
  · change pad t = pad v
    unfold pad MachineState.getMem
    rw [get.mem]
  · change slots t = slots v
    unfold slots Signer.Scan.Stores.OwnerOffer.count MachineState.getWord32 MachineState.getMem
    rw [get.mem]

theorem owner_start {s : MachineState × ℕ} {n : ℕ}
    (path : Prefix image h ownerStop s.1 start n) (budget : n+38*xs.length+reserve ≤ s.2)
    (refusals : pad start = pad s.1) (credit : slots start = slots s.1)
    (a : AtScan (.owner l) start b y ps d xs) (f : OwnerFrame l p c start ps)
    (ptr : start.getReg .x20 = source start) :
    OwnerBlock h l p c b y d start ps xs reserve s xs :=
  ⟨start,ps,n,path,budget,refusals,credit,.initial,a,f,ptr⟩

end Owner
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek
variable {z : Site} {s t : MachineState} {ps : List Word} {d : Word}
    {y : RowLabel} {b : Bool}

private theorem advance (z : Site) (h : Hash) (pc : s.pc = loc z.seek 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Prefix image h z.cut s t 4 ∧ t.pc = z.seek ∧ Write s t (incWord s) := by
  have site : CodeAt image (loc z.seek 51) (part 51 4) := by
    cases z with
    | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have quiet : ∀ u : MachineState, (loc z.seek 51).toNat ≤ u.pc.toNat →
      u.pc.toNat < (loc z.seek 51).toNat + 4 * (part 51 4).length → ¬ z.cut u := by
    intro u lo hi
    have band := And.intro lo hi
    cases z with
    | lower l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
    | owner l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have code : CodeAt (slice (loc z.seek 51) (part 51 4)) (loc z.seek 51) (part 51 4) := by
    apply slice_at <;> cases z with
    | lower l => cases l <;> decide
    | owner l => cases l <;> decide
  have run := symRun_reloc increment (by decide) code s pc (by
    simp only [Result.obligs, increment.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.load 28 (by decide) (by decide), valid.1, valid.load 24 (by decide) (by decide)⟩)
  have back : (out z.seek 51 increment.res s).pc = loc z.seek 0 :=
    TopSeek.dest (x := 0xf34) rfl (by decide)
  rw [loc,Nat.mul_zero,BitVec.add_zero] at back
  have mem (a : Word) : (out z.seek 51 increment.res s).getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  refine ⟨out z.seek 51 increment.res s,((slice_run site quiet run).2.sound h).1,
    back,SymState.regsPreserved (st := increment.res.st) (by decide) s _,rfl,?_,?_⟩
  · rw [mem,if_pos rfl]
  · intro a ne
    rw [mem,if_neg ne]

structure Advanced (z : Site) (s t : MachineState) : Prop where
  pc : t.pc = z.seek
  regs : RegsPreserved (.x1 :: TopSeek.scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  index : s.getReg .x13 = TopSeek.field s 24
  stored : t.getMem (stateAddr s) = incWord s
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

theorem AtScan.empty (a : AtScan z s b y ps d []) (h : Hash) :
    ∃ t n, Prefix image h z.cut s t n ∧ n ≤ 18 ∧ Advanced z s t := by
  have clearCut : Clear z.cut := by
    cases z with
    | lower l => exact clear_lower l
    | owner l => exact clear_owner
  obtain ⟨v,k,path,limit,res,pc,mem⟩ :=
    drained clearCut h a.loaded.layout a.loaded.bucket
  have here : v.pc = loc z.seek 51 := by
    rw [pc]
    change ((z.callPC + 4 + 48) &&& ~~~(1 : Word)) = loc z.seek 51
    cases z with
    | lower l => cases l <;> decide
    | owner l => cases l <;> decide
  have node : v.getReg .x4 = s.getReg .x4 := res.regs .x4 (by decide)
  have stepEq : v.getReg .x13 = s.getReg .x13 := res.regs .x13 (by decide)
  have same : v.mem = s.mem := mem
  have atRoot : stateAddr v = stateAddr s := congrArg (· + 24) node
  obtain ⟨t,run,back,write⟩ := advance z h here (by rw [node]; exact a.row.span)
  refine ⟨t,1+k+4,((call h a.loaded.pc).trans path).trans run,by omega,
    back,?_,write.frame.trans node,a.index,?_,?_⟩
  · have first : RegsPreserved (.x1 :: TopSeek.scratch) s v := by
      intro r hr
      cases r <;> first | exact absurd hr (by decide) | exact res.regs _ (by decide)
    exact first.trans write.regs (fun _ e => e) (fun _ e => List.mem_cons_of_mem _ e)
  · have stored := write.stored
    simp only [incWord,atRoot,stepEq,MachineState.getMem,same] at stored
    exact stored
  · intro q ne
    exact (write.keep q (by rw [atRoot]; exact ne)).trans (congrFun same q)
end

section
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open SignerLog (image)
open SignerLog.Scan.Offers (Arrives)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (stateAddr incWord field)
open WordMem (extractWord32_replaceWord32_other extractWord32_replaceWord32_same)
variable {h : Hash} {p : Place} {b : Bool} {y : RowLabel} {d : Word}
    {z : Site} {s t start : MachineState} {ps : List Word} {xs : List RowLabel}

theorem Advanced.cleared (a : Advanced z s t) : TopSeek.field t 28 = 0 := by
  change (extractWord32 (t.getMem (stateAddr t)) 1).zeroExtend 64 = 0
  have pos : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  rw [pos,a.stored,incWord,(extractWord32_replaceWord32_same _ _).2] <;> rfl

theorem Advanced.incremented (a : Advanced z s t) (small : (TopSeek.field s 24).toNat + 1 < 2^32) :
    (TopSeek.field t 24).toNat = (TopSeek.field s 24).toNat + 1 := by
  change ((extractWord32 (t.getMem (stateAddr t)) 0).zeroExtend 64).toNat = _
  have pos : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  have one : (1 : Word).toNat = 1 := rfl
  rw [pos,a.stored,incWord,(extractWord32_replaceWord32_other _ _).2,
    (extractWord32_replaceWord32_same _ _).1,a.index,BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,
    BitVec.toNat_add_of_lt (by omega),one,Nat.mod_eq_of_lt small]

theorem LowerBlock.next {l : Layer} {c : Fin (newCT (parent l).idx)}
    (a : LowerBlock h l p c b y d start ps xs s []) :
    ∃ w qs t, Arrives h l s t ∧ Reach (.lower l) (Again h l) b y d start ps xs w qs [] ∧
      AtScan (.lower l) w b y qs d [] ∧ LowerFrame l p c w qs ∧ Advanced (.lower l) w t := by
  obtain ⟨w,qs,⟨k,path⟩,seen,scan,frame⟩ := a
  obtain ⟨t,n,exit,_,adv⟩ := scan.empty h
  exact ⟨w,qs,t,⟨k+n,path.trans exit⟩,seen,scan,frame,adv⟩

theorem OwnerBlock.next {l : Tree} {c : Fin (newCT 0)} {reserve budget : ℕ}
    (a : OwnerBlock h l p c b y d start ps xs (18+reserve) (s,budget) []) :
    ∃ w qs t i, Prefix image h ownerStop s t i ∧ i+reserve ≤ budget ∧
      pad t = pad s ∧ slots t = slots s ∧
      Reach (.owner l) (resumed h l) b y d start ps xs w qs [] ∧
      AtScan (.owner l) w b y qs d [] ∧ OwnerFrame l p c w qs ∧ Advanced (.owner l) w t := by
  obtain ⟨w,qs,k,path,room,refusals,credit,seen,scan,frame,_⟩ := a
  obtain ⟨t,n,exit,limit,adv⟩ := scan.empty h
  change k + 38*0 + (18+reserve) ≤ budget at room
  have addr : stateAddr w = 0x101058 := by
    unfold stateAddr
    rw [frame.node]
    rfl
  refine ⟨w,qs,t,k+n,path.trans exit,by omega,?_,?_,seen,scan,frame,adv⟩
  · refine Eq.trans ?_ refusals
    unfold pad
    rw [adv.keep _ (by rw [addr]; decide)]
  · refine Eq.trans ?_ credit
    unfold slots Signer.Scan.Stores.OwnerOffer.count
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,adv.keep _ (by rw [addr]; decide)]
end

section
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field stateAddr)
variable {h : Hash} {b : Bool} {y : RowLabel} {d : Word}
    {z : Site} {s t start : MachineState} {ps qs : List Word} {xs ys : List RowLabel}
    {r : MachineState → MachineState → Prop}

def Returns (z : Site) (r : MachineState → MachineState → Prop) :=
  ∀ u t, r u t → u.getReg .x7 = 0 → Back z u t

theorem owner_returns (h : Hash) (l : Tree) : Returns (.owner l) (resumed h l) :=
  fun _ _ step zero => owner_back zero step.1 step.2

theorem lower_returns (h : Hash) (l : Layer) : Returns (.lower l) (Again h l) :=
  fun _ _ step zero => lower_back zero step

structure Protected (z : Site) (s t : MachineState) : Prop where
  node : t.getReg .x4 = s.getReg .x4
  step : TopSeek.field t 24 = TopSeek.field s 24
  keep : ∀ q, z.safe q → q ≠ z.rootAddr + 24 → t.getMem q = s.getMem q

theorem Reach.protectedArea (a : Reach z r b y d start ps xs s qs ys)
    (ret : Returns z r) : Protected z start s := by
  induction a with
  | initial => exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | @next w u v t ws x rest prev scan go resume get pc ih =>
    have back := ret u v resume ((go.regs .x7 (by decide)).trans scan.row.lazy)
    have same := go.same back scan.row scan.zone
    refine ⟨get.node.trans (same.node.trans ih.node),
      get.same.bit.trans (same.bit.trans ih.step),?_⟩
    intro q safe ne
    obtain ⟨_,_,_,mem,_⟩ := go.rest
    have addr : alignToDword (Scan.cur w) = z.rootAddr+24 := by
      unfold Scan.cur
      rw [scan.zone.root]
      cases z with
      | lower l => cases l <;> decide
      | owner l => cases l <;> decide
    refine (congrFun get.mem q).trans ((back.keep _ safe).trans
      ((congrFun mem q).trans (Eq.trans ?_ (ih.keep _ safe ne))))
    exact MachineState.getMem_setMem_ne (fun e => ne (e.trans addr))

theorem Protected.exit (a : Protected z start s) (root : start.getReg .x4 = z.rootAddr)
    (endAt : Advanced z s t) (small : (TopSeek.field start 24).toNat+1 < 2^32) :
    t.getReg .x4 = z.rootAddr ∧ TopSeek.field t 28 = 0 ∧
    (TopSeek.field t 24).toNat = (TopSeek.field start 24).toNat + 1 ∧
    ∀ q, z.safe q → q ≠ z.rootAddr+24 → t.getMem q = start.getMem q := by
  have cur := a.node.trans root
  refine ⟨endAt.frame.trans cur,endAt.cleared,?_,?_⟩
  · rw [endAt.incremented (by rw [a.step]; exact small),a.step]
  · intro q safe ne
    exact (endAt.keep q (by unfold stateAddr; rw [cur]; exact ne)).trans (a.keep _ safe ne)
end

end Alias29.U2752.LogHeads.Bucket.Site
