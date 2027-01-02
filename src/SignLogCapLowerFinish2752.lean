import SignLogCapLowerPosition2752
import SignLogCapLowerShift2752
import SignLogCapLowerRowFinish2752
import SignLogCapLowerSaveSite2752
import SignLogCapLowerSaved2752
namespace Alias29.U2752.LogHeap.Meter
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LogHeads.Append (pointer)
open LowerFrames (count_le w)
open WordMem
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

theorem Stack.pop (path : Stack l a s i (d+1)) (ptr : s.getReg .x4 = addr i)
    (rows : AllRows l a s) (out : Returned l s t)
    (tag : i = 2 ∨ i = 3 → ∃ z : Fin 128,
      pointer t (record l i (a.len i)+24) = w z.val) : Point l (a.bump i) t (64*d) := by
  have hi := path.bounds.2.1
  cases path with
  | @push j _ step parent wait =>
    have h := Finset.mem_Ico.mp wait.inner
    have := adjacent j step
    have parentEq : supplier j step / 2 = j := by omega
    have small : j < supplier j step := by omega
    have top : j < count l := by omega
    have rest := rows.returned out hi ptr
    rw [parentEq] at rest
    have path' : Stack l (a.bump (supplier j step)) t j d := by
      refine parent.move (fun z hz => out.control hi ptr (hz.trans top)) ?_ (fun _ _ => rfl)
      intro k lt
      have ne : k ≠ supplier j step := by omega
      simp [Account.bump,ne]
    refine Point.back (i := j) (step := step) ⟨path',wait.inner,rest,out.pc,
      (out.regs _ (by decide)).trans ptr,wait.ctrl.move (out.control hi ptr top),wait.len.bump,?_,?_⟩
    · intro lo
      have eq : (a.bump (supplier j step)).len j = a.len j := by simp [Account.bump,small.ne]
      rw [eq]
      exact wait.lower lo
    · intro root
      have label := tag (by omega)
      rw [wait.len.draw,Nat.add_zero] at label
      exact label

theorem Stack.depth (path : Stack l a s i d) : d ≤ 1984 :=
  path.bounds.2.2.1.trans (path.bounds.2.1.le.trans (count_le l))

theorem Stack.nonroot (path : Stack l a s i (d+1)) : 2 ≤ i := by
  have := path.bounds
  omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open WordMem
open LowerFrames (seekPC)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
variable {p : Place}

theorem finish_scan (core : Core l a s) (path : Stack l a s i (d+1))
    (other : Others l a s i) (pc : s.pc = TopSeek.loc (seekPC l) 24)
    (deep : i ∈ below l) (free : a.len i < capacity l i)
    (row : Scanning a s i step r x) (atRow : AtRow s i step r l)
    (ih : Smaller h p l (remaining l a (64*(d+1)+16))) :
    Finish h p l a s (64*(d+1)+16) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have pair : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,(Finset.mem_Ico.mp deep).2⟩
  have depth := path.depth
  have valid := core.arena.valid
  have site := core.frames.site core.arena lo hi free atRow.ptr core.mode core.ctrl core.root
  have b := atRow.bounds core.frames valid deep row core.mode core.root
  obtain ⟨v,le,paid,miss|hit⟩ := site.finish_row p h deep core.ports pc b (row.len.drawn l)
    row.len.peer row.index
  · obtain ⟨t,run,next,pos,chg,_⟩ := miss
    have idle := row.exhaust valid pair atRow.ptr atRow.index next chg
    have rows := (other.scan hi atRow.ptr chg v).restore (.inl ⟨_,idle⟩)
    have point : Point l (a.scan i v) t (64*(d+1)+34) :=
      .down (path.scan v atRow.ptr chg) rows pos (chg.frame.trans atRow.ptr) deep free idle
    have tail := ih (core.changed hi atRow.ptr chg paid.valid) point (paid.pays depth).less
    exact Until.steps tail run (pass_change hi atRow.ptr chg) (paid.pays depth)
  obtain ⟨_,price,t,u,run,chg,out⟩ := hit
  have paidSave := price.pays (by omega : d ≤ 1984)
  have pass := pass_change hi atRow.ptr chg
  rcases out with ⟨tr,pad,stop,no⟩ | ⟨done,arena,tag⟩
  · exact terminal run (pass.trans ⟨tr,pad⟩) stop no
      ((Nat.le_add_right ..).trans paidSave.blocks) ((Nat.le_add_right ..).trans paidSave.cost)
  have ptr := chg.frame.trans atRow.ptr
  have state := core.changed hi atRow.ptr chg paid.valid
  have rows := (other.scan hi atRow.ptr chg v).restore
    (row.match_cursor valid pair atRow.ptr le paid chg)
  have next := (path.scan v atRow.ptr chg).pop ptr rows done tag
  have tail := ih (state.saved lo hi ptr free done arena) next paidSave.less
  have tr := done.transfer ptr hi
  exact Until.pay tail run (pass.trans ⟨tr.1,tr.2⟩) paidSave
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open LowerFrames (count addr_nat count_le)
open OwnerMatched.Meter (effect)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open LowerFrames (tipPC)

theorem SaveSite.finish_tip (h : Hash) (site : SaveSite l a j m s)
    (tip : count l / 2 ≤ j) (pc : s.pc = tipPC l) (ready : TopHash.TipReady s) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s
      (blocks l) (103+7*a.len j) ∧ Returned l s t ∧ Arena l (a.bump j) t := by
  have deep : 4 ≤ j := by
    cases l <;> simp only [count,LowerFrames.choose] at tip <;> omega
  have hi := site.hi.trans_le (count_le l)
  have low : (s.getReg .x4).toNat < 0xc0000 := by
    rw [site.ptr,addr_nat hi.le,LowerFrames.base]
    omega
  have below : TopHash.parent s ≠ s.getReg .x6 := by
    rw [site.par,site.root]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (by omega : j/2 ≤ 1984),addr_nat (by decide : 1 ≤ 1984),
      LowerFrames.base,LowerFrames.base] at h
    omega
  obtain ⟨t,v,path,draw,out⟩ := OwnerMatched.Meter.leaf_deep h pc ready site.tab site.mode below
  have e := effect site.tab site.mode draw.frame out
  have arena := site.arena.deep deep site.hi site.free site.tab site.base site.slot
    low site.mode draw.frame (by intro inner; omega) out
  exact ⟨_,path,returned_deep e site.hi site.base site.slot site.free,arena⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open WordMem
open LowerFrames (seekPC tipPC)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
variable {p : Place}

theorem finish_leaf (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = tipPC l) (ptr : s.getReg .x4 = addr i)
    (tip : count l / 2 ≤ i) (free : a.len i < capacity l i)
    (ih : Smaller h p l (remaining l a (64*(d+1)+6))) :
    Finish h p l a s (64*(d+1)+6) := by
  have lo := path.nonroot
  have hi := path.bounds.2.1
  have site := core.frames.site core.arena lo hi free ptr core.mode core.ctrl core.root
  have ready := (core.frames.read i (by omega) hi).tip ptr hi tip core.ports
  obtain ⟨u,run,out,arena⟩ := site.finish_tip h tip pc ready
  have deep : 4 ≤ i := by cases l <;> simp only [count,LowerFrames.choose] at tip <;> omega
  have next := path.pop ptr rows out (by intro early; omega)
  have state := core.saved lo hi ptr free out arena
  have depth := path.depth
  have price := tip_pays core.arena.valid deep hi free (by omega : d ≤ 1984)
  have tail := ih state next price.less
  have pass := out.transfer ptr hi
  have maxBlocks : blocks l ≤ 2 := by cases l <;> decide
  exact Until.pay tail (run.weaken maxBlocks le_rfl) ⟨pass.1,pass.2⟩ price

theorem finish_full (core : Core l a s) (path : Stack l a s i (d+1))
    (ptr : s.getReg .x4 = addr i) (pc : s.pc = seekPC l) (full : a.len i = capacity l i) :
    Finish h p l a s (64*(d+1)) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have f := core.frames.read i (by omega) hi
  rcases f.visit lo hi ptr core.root pc full.le with ⟨_,u,run,pos,keep⟩|⟨lt,_⟩
  · have depth := path.depth
    have enough := ample core.arena.valid (by omega : 64*(d+1) ≤ 130000)
    obtain ⟨stop,no⟩ := miss_stop p ((keep.regs .x3 (by decide)).trans core.ctrl) pos
    exact terminal (.steps run (.next rfl)) (pass_kept keep) stop no (Nat.zero_le _) (by omega)
  · omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open WordMem
open LowerFrames (seekPC)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

variable {p : Place}

variable {q : Nat}

theorem finish_down (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = seekPC l) (ptr : s.getReg .x4 = addr i)
    (deep : i ∈ below l) (free : a.len i < capacity l i) (idle : Idle a s i step)
    (phase : q ≤ 64*(d+1)+34) (ih : Smaller h p l (remaining l a q)) :
    Finish h p l a s q := by
  obtain ⟨t,run,pos,keep,node⟩ := idle.down core.frames deep free ptr core.root core.mode pc
    core.arena.valid
  have z := Finset.mem_Ico.mp deep
  have wait : Waiting l a s i step := ⟨Finset.mem_Ico.mpr ⟨by omega,z.2⟩,
    idle.ctrl,idle.len,fun _ => ⟨idle.index,free⟩⟩
  have next := (path.push wait).kept keep
  have depth := next.depth
  have price := phases core.arena.valid (q := q) (k := 64*(d+1+1)) (d := 18)
    (by omega) (by omega) (by decide)
  have tail := ih (core.kept keep) (.seek next (rows.kept keep) pos node) price.less
  exact Until.steps tail run (pass_kept keep) price

theorem finish_seek (core : Core l a s) (path : Stack l a s i (d+1))
    (rows : AllRows l a s) (pc : s.pc = seekPC l) (ptr : s.getReg .x4 = addr i)
    (ih : Smaller h p l (remaining l a (64*(d+1)))) :
    Finish h p l a s (64*(d+1)) := by
  have hi := path.bounds.2.1
  have lo := path.nonroot
  have depth := path.depth
  have len := core.arena.valid.length _ lo hi
  rcases Nat.lt_or_eq_of_le len with free|full
  case inr => exact finish_full core path ptr pc full
  by_cases tip : count l/2 ≤ i
  · have f := core.frames.read i (by omega) hi
    rcases f.visit lo hi ptr core.root pc len with ⟨bad,_⟩|⟨_,u,run,pos,node,keep⟩
    · omega
    rw [if_pos tip] at pos
    have price := phases core.arena.valid (q := 64*(d+1)) (k := 64*(d+1)+6)
      (d := 6) (by omega) (by omega) (by decide)
    have next : Point l a u (64*(d+1)+6) := .leaf (path.kept keep) (rows.kept keep)
      (pos.trans (by cases l <;> rfl)) node tip free
    exact Until.steps (ih (core.kept keep) next price.less) run (pass_kept keep) price
  have deep : i ∈ below l := Finset.mem_Ico.mpr ⟨lo,by omega⟩
  rcases rows i deep with ⟨step,idle⟩|⟨step,r,row⟩
  · exact finish_down core path rows pc ptr deep free idle (by omega) ih
  obtain ⟨t,run,pos,keep,atRow⟩ := row.resume core.frames deep free ptr core.root
    core.mode pc core.arena.valid
  have price := phases core.arena.valid (q := 64*(d+1)) (k := 64*(d+1)+16)
    (d := 15) (by omega) (by omega) (by decide)
  have next : Point l a t (64*(d+1)+16) := .scan (path.kept keep)
    ((rows.kept keep).others i) pos deep free (row.kept keep) atRow
  exact Until.steps (ih (core.kept keep) next price.less) run (pass_kept keep) price
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base)
open WordMem
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

open LogHeads.FreshDraw (drawChild peerChild lower_root_valid root_fresh_descend RootState)
open TopSeek (first_eq)
variable {p : Place}

theorem root_pair (l : Layer) : 1 ∈ pairs l := by
  rw [pairs,Finset.mem_Ico]; cases l <;> decide

theorem root_addresses (step : Nat) :
    drawChild 0x92040 step = addr (supplier 1 step) ∧
    peerChild 0x92040 step = addr (partner 1 step) := by
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e <;>
    rw [drawChild,peerChild,supplier,partner,e] <;> decide

theorem finish_fresh (core : Core l a s) (rows : AllRows l a s) (pc : s.pc = seekPC l)
    (fresh : RootFresh s 0x92040 step) (len : Lengths a 1 step 0)
    (ih : Smaller h p l (remaining l a 38)) : Finish h p l a s 38 := by
  obtain ⟨u,run,pos,node,_,_,_,_,_,keep,_⟩ := root_fresh_descend (lower_window l) pc fresh
  have wait : Waiting l a s 1 step :=
    ⟨root_pair l,⟨fresh.toRootState.stepWord,fresh.curZero⟩,len,by intro bad; omega⟩
  have path := (Stack.push .root wait).kept keep
  have price := phases core.arena.valid (q := 38) (k := 64*1) (d := 13)
    (by decide) (by decide) (by decide)
  have point := Point.seek path (rows.kept keep) pos (node.trans (root_addresses step).1)
  exact Until.steps (ih (core.kept keep) point price.less) run (pass_kept keep) price

theorem Returning.child (p : Place) (core : Core l a s) (back : Returning l a s 1 d step) :
    ∃ z, ChildBack p l step (partner 1 step) (a.len (partner 1 step))
      (supplier 1 step) (a.len (supplier 1 step)) s z := by
  have pair := root_pair l
  have small := back.len.small core.arena.valid pair
  have root := core.frames.read 1 le_rfl (by cases l <;> decide)
  have left := root.left
  rw [if_pos (Finset.mem_Ico.mp pair).2] at left
  have st : RootState s 0x92040 step := by
    refine ⟨lower_root_valid,by omega,core.root,core.mode,left,?_⟩
    change (TopSeek.word s (addr 1) 24).toNat = _
    rw [back.ctrl.index,bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨z,label⟩ := back.label rfl
  obtain ⟨draw,peer⟩ := root_addresses step
  have := adjacent 1 step
  have countOk : 4 ≤ count l := by cases l <;> decide
  have k := core.frames.read (supplier 1 step) (by omega) (by omega)
  have j := core.frames.read (partner 1 step) (by omega) (by omega)
  have valid := back.len.drawn l
  refine ⟨z,back.pc,core.ctrl,st,back.ctrl.cur,back.ptr.trans draw.symm,?_,?_,?_,
    valid.lt,label,core.arena.toForest.trail p valid⟩
  · rw [draw,k.par,show supplier 1 step / 2 = 1 by omega]; rfl
  · rw [draw,first_eq,k.base]
  · rw [peer]
    have hi : partner 1 step < count l := by omega
    exact (TopSeek.word_eq_getWord32 (frame_low hi).1.align s 8).symm.trans j.limit
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w)
open WordMem
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

variable {p : Place}

variable {xs : List Word} {z : Word} {cap budget : Nat}

theorem finish_cycle (core : Core l a s) (rows : AllRows l a s)
    (len : Lengths a 1 step 1)
    (cy : Cycle p l step (partner 1 step) (a.len (partner 1 step))
      (supplier 1 step) (a.len (supplier 1 step)) s xs z cap)
    (room : cap + remaining l a 38 ≤ budget)
    (next : ∀ u, Core l a u → Point l a u 38 → Finish h p l a u 38) :
    Until h p l (Entry p l) s (blocksLeft l a) budget := by
  obtain ⟨u,c,run,le,tr,pad,e,regs,out⟩ := cy
  have cur := core.root_step e regs
  have ready := rows.root_step e
  rcases out with ⟨_,_,fresh⟩ | ⟨_,stop,again⟩
  · have tail := next u cur (.fresh ready fresh.pc fresh.root len.next)
    exact Until.pre tail (.steps run (.next rfl)) ⟨tr,pad⟩ (by omega) (by omega)
  refine ⟨u,0,c,blocksLeft l a,remaining l a 38,.steps run (FixedSegment.next (h := h) (post := fun w => w = u) (s := u) rfl),by omega,by omega,
    ⟨tr,pad⟩,stop,?_⟩
  intro t go
  exact ⟨a,38,cur.resume go,rfl,rfl,.inr ⟨rfl,ready.resume go,step,_,_,len,again h t go⟩⟩

theorem finish_root_back (core : Core l a s) (back : Returning l a s 1 0 step)
    (ih : Smaller h p l (remaining l a 0)) : Finish h p l a s 0 := by
  obtain ⟨i,child⟩ := back.child p core
  have := adjacent 1 step
  obtain ⟨ps,ends,left⟩ := core.arena.indexed (partner 1 step) (by omega)
  obtain ⟨qs,rest,right⟩ := core.arena.indexed (supplier 1 step) (by omega)
  have cycle := child.cycle left right (back.len.small core.arena.valid (root_pair l))
  have price := phases core.arena.valid (q := 0) (k := 38) (d := 34)
    (by decide) (by decide) (by decide)
  have rows : AllRows l a s := by
    intro j hj
    have := Finset.mem_Ico.mp hj
    exact back.rows j hj (by omega)
  exact finish_cycle core rows back.len cycle price.cost (fun _ c pt => ih c pt price.less)

theorem finish_pending (h : Hash) (core : Core l a s) (hold : Suspended p l a s)
    (next : ∀ u, Core l a u → Point l a u 38 → Finish h p l a u 38) :
    Until h p l (Entry p l) s (blocksLeft l a) (remaining l a 38+56) := by
  obtain ⟨rows,step,xs,z,len,pending⟩ := hold
  have cycle := pending.cycle (len.small core.arena.valid (root_pair l))
  exact finish_cycle core rows len cycle (by omega) next
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open WordMem
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

variable {h : Hash} {x : Word} {r : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
variable {p : Place}

variable {q : Nat}

theorem finish_back (core : Core l a s) (back : Returning l a s i d step)
    (ih : Smaller h p l (remaining l a (64*d))) : Finish h p l a s (64*d) := by
  have bounds := back.path.bounds
  cases d with
  | zero =>
    have eq := bounds.2.2.2.mp rfl
    subst i
    exact finish_root_back core back ih
  | succ n =>
    have lo := back.path.nonroot
    have depth := back.path.depth
    have deep : i ∈ below l := Finset.mem_Ico.mpr ⟨lo,(Finset.mem_Ico.mp back.inner).2⟩
    have row : Scanning a s i step 0 0 :=
      ⟨back.ctrl,back.len,(back.lower lo).1,Nat.zero_le _⟩
    obtain ⟨u,path,pc,keep,atRow⟩ := row.up core.frames core.arena.valid deep back.pc back.ptr
    have point : Point l a u (64*(n+1)+16) := .scan (back.path.kept keep)
      (back.rows.kept keep) pc deep (back.lower lo).2 (row.kept keep) atRow
    have price := phases core.arena.valid (q := 64*(n+1)) (k := 64*(n+1)+16) (d := 6)
      (by omega) (by omega) (by decide)
    exact Until.steps (ih (core.kept keep) point price.less) path (pass_kept keep) price

theorem finish_case (core : Core l a s) (point : Point l a s q)
    (ih : Smaller h p l (remaining l a q)) : Finish h p l a s q := by
  cases point with
  | fresh rows pc root len => exact finish_fresh core rows pc root len ih
  | seek path rows pc ptr => exact finish_seek core path rows pc ptr ih
  | leaf path rows pc ptr tip free => exact finish_leaf core path rows pc ptr tip free ih
  | down path rows pc ptr deep free idle =>
    exact finish_down core path rows pc ptr deep free idle le_rfl ih
  | scan path rows pc deep free row atRow =>
    exact finish_scan core path rows pc deep free row atRow ih
  | back ret => exact finish_back core ret ih

theorem finish_point (h : Hash) (p : Place) (core : Core l a s) (point : Point l a s q) :
    Finish h p l a s q := by
  suffices ∀ fuel, ∀ {b u k}, Core l b u → Point l b u k →
      remaining l b k = fuel → Finish h p l b u k from this _ core point rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro a s q core point eq
    apply finish_case core point
    intro b u k next pos lt
    rw [eq] at lt
    exact ih _ lt next pos rfl

theorem finish_entry (h : Hash) {b o : Nat} (entry : Entry p l s b o) :
    Until h p l (Entry p l) s b (o+56) := by
  obtain ⟨a,q,core,rfl,rfl,here|⟨rfl,hold⟩⟩ := entry
  · obtain ⟨u,c,n,left,rest,path,blocks,cost,pass,stop,tail⟩ := finish_point h p core here
    exact ⟨u,c,n,left,rest,path,blocks,by omega,pass,stop,tail⟩
  · exact finish_pending h core hold (fun _ state pt => finish_point h p state pt)
end
end
end Alias29.U2752.LogHeap.Meter
