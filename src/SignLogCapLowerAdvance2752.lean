import SignLogCapLowerCalls2752
import SignLogCapFreshDraw2752
import SignLogCapLowerOrient2752
import SignLogCapLowerTrail2752
import SignRouteOfferLoop

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC count)
open LogHeads (scanPC)
open LogHeads.FreshDraw (CapSeekWindow RootState drawChild peerChild reload_resumed_with_step)
open TopSeek (word first Kept)
open LogHeads.Scan (Held saved cur)
variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {p d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

theorem lower_window (l : Layer) : CapSeekWindow SignerLog.image (seekPC l) := by
  constructor <;> cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem read_cursor (root : s.getReg .x4 = 0x92040) :
    TopSeek.word s 0x92040 28 = saved s := by
  rw [TopSeek.word_eq_getWord32 (by decide),saved,cur,root]
  rfl

theorem Room.tag (r : Room l j p) (hi : j < count l) :
    accessValid (p+24) 4 = true := by
  have h := r.bounds hi
  have a := r.align
  have num : (p+24).toNat = p.toNat+24 := by
    rw [BitVec.toNat_add,show (24 : Word).toNat = 24 by rfl,Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> rw [num] <;> (try unfold MEMORY_BYTES) <;> omega

structure OnScan (l : Layer) (step : ℕ) (s : MachineState) : Prop where
  pc : s.pc = scanPC l
  state : RootState s 0x92040 step
  atRoot : s.getReg .x4 = 0x92040
  draw : s.getReg .x9 = drawChild 0x92040 step
  peer : s.getReg .x8 = peerChild 0x92040 step
  index : s.getReg .x13 = BitVec.ofNat 64 step
  side : s.getReg .x14 = BitVec.ofNat 64 (step%2)
  tag : accessValid (s.getReg .x20 + 24) 4 = true
  limit : saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true

theorem reload (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (pc : s.pc = seekPC l) (state : RootState s 0x92040 step)
    (root : s.getReg .x4 = 0x92040) (hold : Held s (live l j n) xs d)
    (base : first s (drawChild 0x92040 step) = lists l k) (lt : step/2 < m) :
    ∃ t, Steps SignerLog.image s 19 19 t ∧ Kept s t ∧ OnScan l step t ∧
      t.getReg .x20 = record l k (step/2) ∧ Resident l j n t ps ends ∧
      Resident l k m t qs rest ∧ Held t (live l j n) xs d := by
  have nz : TopSeek.word s 0x92040 28 ≠ 0 := by rw [read_cursor root]; exact hold.nz
  obtain ⟨t,run,here,st,pos,draw,peer,index,side,ptr,keep⟩ :=
    reload_resumed_with_step (lower_window l) pc state root nz
  rw [base] at ptr
  have recEq : t.getReg .x20 = record l k (step/2) := ptr
  have eq : saved t = saved s := by
    simp only [saved,cur,pos,root,LogHeads.Append.pointer,WordMem.getWord32_eq,
      MachineState.getMem,keep.mem]
  have held : Held t (live l j n) xs d := hold.frame eq (by
    intro x hx
    simp only [LogHeads.Append.pointer,WordMem.getWord32_eq,MachineState.getMem,keep.mem])
  refine ⟨t,run,keep,⟨here.trans (by cases l <;> rfl),st,pos,draw,peer,index,side,?_,
    fun z => (held.nz z).elim⟩,recEq,a.mem keep.mem,b.mem keep.mem,held⟩
  exact (room_live b.valid b.size ⟨step/2,lt,recEq⟩).tag b.valid
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Signer.Scan.Attached.Route.LowerCall (Stop Transfer Safe parent)
open Signer.Scan.Stores.UpperOffer (Entry)
open Uniform2752.Digest (Place)
open LowerFrames (count)
open LogHeads.Scan (Held)
variable {l : Layer} {s t : MachineState} {x y d : Word} {j : ℕ} {p : Place}
    {xs : List Word} {liveSet : Word → Prop}

def order (side x y : Word) := if side = 0 then (x,y) else (y,x)

theorem Room.entry (a : Room l j x) (hi : j < count l) : Entry x := by
  have b := a.bounds hi
  exact ⟨b.1,b.2.trans (by decide),a.align⟩

theorem orient (pc : s.pc = LogHeads.pairPC l) (root : s.getReg .x4 = s.getReg .x6)
    (partner : s.getReg .x16 = y+32) (side : s.getReg .x14 = x) :
    Steps SignerLog.image s 5 5 (Orient.placed l s (order x (s.getReg .x20) y).1
      (order x (s.getReg .x20) y).2) := by
  by_cases zero : x = 0
  · rw [order,if_pos zero]
    exact Orient.left pc root partner (side.trans zero)
  rw [order,if_neg zero]
  exact Orient.right pc root partner (fun e => zero (side.symm.trans e))

structure Delivery (l : Layer) (s t : MachineState) (y : Word) : Prop where
  pc : t.pc = (parent l).base
  ctrl : t.getReg .x3 = 0xb2000
  base : t.getReg .x2 = s.getReg .x2
  root : t.getReg .x4 = 0x92040
  ref : t.getReg .x6 = 0x92040
  mode : t.getReg .x7 = 0
  pair : (t.getReg .x17,t.getReg .x18) = order (s.getReg .x14) (s.getReg .x20) y
  frame : ∀ a : Word, a ≠ 0x92058 → t.getMem a = s.getMem a

theorem Delivery.transfer (a : Delivery l s t y) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  refine ⟨⟨a.base,a.frame _ (by decide),a.frame _ (by decide),?_⟩,a.frame _ (by decide)⟩
  intro w hw
  apply a.frame
  rintro rfl
  exact absurd hw (by unfold Safe; decide)

theorem Delivery.stop (a : Delivery l s t y) (left : Entry (s.getReg .x20))
    (right : Entry y)
    (trail : Linked p l s (depth p l) (order (s.getReg .x14) (s.getReg .x20) y)) :
    Stop p l t := by
  refine ⟨a.ctrl,.inr a.pc,?_,?_⟩
  · intro _ _
    change Entry (t.getReg .x17,t.getReg .x18).1 ∧ Entry (t.getReg .x17,t.getReg .x18).2
    rw [a.pair,order]
    split
    · exact ⟨left,right⟩
    · exact ⟨right,left⟩
  · intro _ _ _
    rw [← a.pair] at trail
    apply Linked.path
    apply trail.frame
    intro z hz hi
    unfold Signer.Scan.Lower.Cell at hz
    apply a.frame
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega),
      show (0x92058 : Word).toNat = 0x92058 by rfl] at num
    omega

theorem hold_placed (a : Held s liveSet xs d) (l : Layer) (x y : Word) :
    Held (Orient.placed l s x y) liveSet xs d :=
  a.frame rfl (fun _ _ => rfl)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Scan (Suffix Held cur)
open LogHeads.FreshDraw (RootState)
variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {d y : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

theorem root_write (state : RootState s 0x92040 step)
    (ref : t.getReg .x6 = 0x92040) (mode : t.getReg .x7 = 0)
    (v : BitVec 32) (mem : t.mem = (s.setWord32 0x9205c v).mem) :
    RootState t 0x92040 step := by
  have word (off : ℕ) (valid : accessValid (0x92040 + BitVec.ofNat 64 off) 4 = true)
      (ne : (0x9205c : Word) ≠ 0x92040 + BitVec.ofNat 64 off) :
      TopSeek.word t 0x92040 off = TopSeek.word s 0x92040 off := by
    rw [TopSeek.word_eq_getWord32 (by decide),TopSeek.word_eq_getWord32 (by decide)]
    have eq := LogHeads.Append.other_link (s := s) (by decide) valid ne v
    simp only [LogHeads.Append.pointer,WordMem.getWord32_eq,MachineState.getMem,mem] at eq ⊢
    exact eq
  exact ⟨state.layout,state.stepLt,ref,mode,(word 16 (by decide) (by decide)).trans state.leftPtr,
    (congrArg BitVec.toNat (word 24 (by decide) (by decide))).trans state.stepVal⟩

theorem OnScan.hit (r : OnScan l step s) (ctrl : s.getReg .x3 = 0xb2000)
    (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (suffix : Suffix s (live l j n) (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 19 ∧ Delivery l s t y ∧
      RootState t 0x92040 step ∧ Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      Held t (live l j n) xs d ∧ t.mem = (s.setWord32 0x9205c ((y+28).truncate 32)).mem ∧
      ∀ z : Reg, z ∉ [.x1,.x16,.x17,.x18,.x21,.x23] → t.getReg z = s.getReg z := by
  obtain ⟨u,c,run,cost,out,one,two,result⟩ :=
    a.scanCall b r.pc r.tag r.state.rootReg r.limit r.atRoot suffix
  rcases result with empty|⟨x,ys,eq,_,pc,reg,mem,_,held⟩
  · cases empty.1
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  have root : u.getReg .x4 = 0x92040 := (out.regs .x4 (by decide)).trans r.atRoot
  have ref : u.getReg .x6 = 0x92040 := (out.regs .x6 (by decide)).trans r.state.rootReg
  have mode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans r.state.lazyMode
  have side : u.getReg .x14 = s.getReg .x14 := out.regs .x14 (by decide)
  have supplier : u.getReg .x20 = s.getReg .x20 := out.regs .x20 (by decide)
  have finish := orient pc (root.trans ref.symm) reg side
  rw [supplier] at finish
  let pair := order (s.getReg .x14) (s.getReg .x20) y
  let t := Orient.placed l u pair.1 pair.2
  rw [cur,r.atRoot] at mem
  have write : t.mem = (s.setWord32 0x9205c ((y+28).truncate 32)).mem := mem
  refine ⟨t,_,run.trans finish,by omega,
    ⟨rfl,(out.regs .x3 (by decide)).trans ctrl,out.regs .x2 (by decide),root,ref,mode,
      rfl,?_⟩,root_write r.state ref mode _ write,one.mem rfl,two.mem rfl,
      hold_placed held l _ _,write,?_⟩
  · intro w hw
    exact (congrFun write w).trans (MachineState.getMem_setMem_ne (fun e => hw e))
  · intro z hz
    have keep := out.regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
    cases z <;> first | exact absurd hz (by decide) | exact keep
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Safe)
open LowerFrames (seekPC)
open LogHeads.Scan (Suffix)
open LogHeads.FreshDraw (RootState RootFresh advance_half_step)
variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word}

def ExceptRoot (s t : MachineState) := ∀ a : Word, a ≠ 0x92058 → t.getMem a = s.getMem a

theorem ExceptRoot.pointer (e : ExceptRoot s t) {q : Word} (hi : 0xc0000 ≤ q.toNat) :
    LogHeads.Append.pointer t q = LogHeads.Append.pointer s q := by
  have ne : alignToDword q ≠ 0x92058 := by
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [alignToDword_toNat,show (0x92058 : Word).toNat = 0x92058 by rfl] at num
    omega
  rw [LogHeads.Append.pointer,LogHeads.Append.pointer,WordMem.getWord32_eq,
    WordMem.getWord32_eq,e _ ne]

theorem ExceptRoot.transfer (e : ExceptRoot s t) (base : t.getReg .x2 = s.getReg .x2) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  refine ⟨⟨base,e _ (by decide),e _ (by decide),?_⟩,e _ (by decide)⟩
  intro w hw
  apply e
  rintro rfl
  exact absurd hw (by unfold Safe; decide)

theorem Resident.advance (a : Resident l j n s ps ends) (e : ExceptRoot s t) :
    Resident l j n t ps ends := by
  refine ⟨a.row,a.size,a.bank.frame (fun i => e.pointer (head_span a.row i).1) ?_,a.len⟩
  intro x hx
  exact e.pointer ((list_span a.valid.le).1.trans ((room_live a.valid a.size hx).inside a.valid).lo)

theorem OnScan.advance (r : OnScan l step s) (bound : step+1 < 2^32)
    (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (suffix : Suffix s (live l j n) [] d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 18 ∧ t.pc = seekPC l ∧
      RootFresh t 0x92040 (step+1) ∧ Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      ExceptRoot s t ∧ Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
      ∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z := by
  obtain ⟨u,c,run,cost,out,_,_,result⟩ :=
    a.scanCall b r.pc r.tag r.state.rootReg r.limit r.atRoot suffix
  rcases result with ⟨_,pc,mem⟩|⟨x,ys,eq,_⟩
  · have root : u.getReg .x4 = 0x92040 := (out.regs .x4 (by decide)).trans r.atRoot
    have ref : u.getReg .x6 = 0x92040 := (out.regs .x6 (by decide)).trans r.state.rootReg
    have mode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans r.state.lazyMode
    have ix : u.getReg .x13 = BitVec.ofNat 64 step := (out.regs .x13 (by decide)).trans r.index
    have state : RootState u 0x92040 step := by
      refine ⟨r.state.layout,r.state.stepLt,ref,mode,?_,?_⟩
      · simp only [TopSeek.word,MachineState.getMem,mem]
        exact r.state.leftPtr
      · simp only [TopSeek.word,MachineState.getMem,mem]
        exact r.state.stepVal
    obtain ⟨t,adv,here,fresh,_,regs,_,frame⟩ := advance_half_step (lower_window l)
      (pc.trans (by cases l <;> rfl)) state root ix bound
    have e : ExceptRoot s t := fun w hw => (frame w hw).trans (congrFun mem w)
    have keep (z : Reg) (hz : z ∉ .x1 :: TopSeek.scratch) : t.getReg z = s.getReg z := by
      have one := out.regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
      have two := regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
      cases z <;> first | exact absurd hz (by decide) | exact two.trans one
    have tr := e.transfer (keep .x2 (by decide))
    exact ⟨t,_,run.trans adv,by omega,here,fresh,a.advance e,b.advance e,e,tr.1,tr.2,keep⟩
  cases eq
end

end Alias29.U2752.LogHeap.Meter
