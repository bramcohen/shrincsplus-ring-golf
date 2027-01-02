import SignMenuCachedLinks
import EvaluatedHashStep
import IssuedPaths

/-! Reload the two saved pointers and send the ordered pair of
cached endpoints to HASH. -/
namespace Alias29.U2752.Signer.Scan.Stores.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Issued
set_option autoImplicit false
set_option maxRecDepth 22000
section
set_option maxHeartbeats 1800000

def rootCode : List (BitVec 32) :=
  [0x81013383, 0x03049313, 0x0063e3b3, 0x00753423, 0x02053823, 0x02053c23,
   0x010a6303, 0x014a6383, 0x00033683, 0x00833703, 0x01033783, 0x0003b803,
   0x0083b883, 0x0103b903, 0x02879793, 0x02991913, 0x0127e333, 0x50036313,
   0x00653023, 0x00d53823, 0x00e53c23, 0x03053023, 0x03153423, 0x00000073]

theorem root_at : CodeAt image 0x6f60 rootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev header.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 48#64))
  let e1 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))
  let e2 : E := (.ld e1)
  let e3 : E := (.bin .or e2 e0)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e3 }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, e3)], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8]⟩, (.c 0x6f78#64), .fuel, 6, 6⟩
theorem header : (symRun {} (rootCode.take 6) 0x6f60#64 6) = some header.res := by rfl
abbrev packet.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 40#64))
  let e3 : E := (.bin .add (.reg .x7) (.c 16#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .sll e4 (.c 41#64))
  let e6 : E := (.bin .or e2 e5)
  let e7 : E := (.bin .or e6 (.c 0x500#64))
  let e8 : E := (.ld (.reg .x6))
  let e9 : E := (.bin .add (.reg .x6) (.c 8#64))
  let e10 : E := (.ld e9)
  let e11 : E := (.ld (.reg .x7))
  let e12 : E := (.bin .add (.reg .x7) (.c 8#64))
  let e13 : E := (.ld e12)
  ⟨⟨{ RegFile.init with r6 := e7, r13 := e8, r14 := e10, r15 := e2, r16 := e11, r17 := e13, r18 := e5 }, [(⟨(some (.reg .x10)), 40#64⟩, e13), (⟨(some (.reg .x10)), 32#64⟩, e11), (⟨(some (.reg .x10)), 24#64⟩, e10), (⟨(some (.reg .x10)), 16#64⟩, e8), (⟨(some (.reg .x10)), 0#64⟩, e7)], [.valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8, .valid ⟨(some (.reg .x7)), 16#64⟩ 8, .valid ⟨(some (.reg .x7)), 8#64⟩ 8, .valid ⟨(some (.reg .x7)), 0#64⟩ 8, .valid ⟨(some (.reg .x6)), 16#64⟩ 8, .valid ⟨(some (.reg .x6)), 8#64⟩ 8, .valid ⟨(some (.reg .x6)), 0#64⟩ 8]⟩, (.c 0x6fbc#64), .ecall, 15, 15⟩
theorem packet : (symRun {} (rootCode.drop 8) 0x6f80#64 16) = some packet.res := by rfl

variable {s t u : MachineState} {g : Args} {i : Nat}

def OutsidePacket (a : Word) := a.toNat < 0x2000 ∨ 0x2060 ≤ a.toNat

def Frame (s t : MachineState) := ∀ a, OutsidePacket a → t.getMem a = s.getMem a

theorem Frame.trans (f : Frame s t) (r : Frame t u) : Frame s u :=
  fun a ha => (r a ha).trans (f a ha)

theorem Frame.link (f : Frame s t) (v : Valid g) (hi : i < 2) :
    t.getWord32 (g.link i) = s.getWord32 (g.link i) := by
  unfold MachineState.getWord32
  rw [f _ (.inr ?_)]
  have := v.lo
  rw [alignToDword_toNat,v.link_nat hi]
  omega

theorem Frame.saved (f : Frame s t) : Cached.saved t = Cached.saved s := by
  unfold Cached.saved
  repeat' rw [f _ (by unfold OutsidePacket; decide)]

theorem Frame.read {p : Word} (f : Frame s t) (a : Half p) (k : Word) (small : k.toNat ≤ 56) :
    t.getMem (p+k) = s.getMem (p+k) := by
  apply f
  right
  have := a.lo
  rw [a.add _ small]; omega

private theorem begin_root (pc : s.pc = 0x6f60) (c : Ready g s) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = 0x6f78 ∧ Ready g t ∧ Frame s t ∧
      t.getMem 0x2008 = s.getMem 4320 ||| (g.owner <<< (48 : Nat)) ∧
      t.getMem 0x2030 = 0 ∧ t.getMem 0x2038 = 0 ∧
      WalkRegs s t := by
  have code : CodeAt image 0x6f60 (rootCode.take 6) := CodeAt.sub root_at 0 6 (by decide)
  have ok : header.res.obligs s := by
    simp only [Result.obligs,header.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c.state,c.src]
    decide
  refine ⟨_,symRun_sound header code s pc ok,rfl,
    ⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,?_,?_,?_,?_,⟨rfl,rfl⟩⟩
  · intro a ha
    apply Result.toState_getMem_frame
    simp only [header.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,c.src] <;>
      rintro rfl <;> exact absurd ha (by unfold OutsidePacket; decide)
  all_goals
    simp only [Result.toState_getMem,header.res,memEval,Addr.eval,E.eval,BinOp.eval,c.src,c.state,c.owner]
    rfl

private theorem read_links (pc : s.pc = 0x6f78) (v : Valid g) (c : Ready g s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = 0x6f80 ∧ Ready g t ∧ t.mem = s.mem ∧
      t.getReg .x6 = (s.getWord32 (g.link 0)).zeroExtend 64 ∧
      t.getReg .x7 = (s.getWord32 (g.link 1)).zeroExtend 64 ∧
      WalkRegs s t := by
  have ok (k : Word) (small : k.toNat ≤ 20) (al : k.toNat % 4 = 0) :
      accessValid (s.getReg .x20 + k) 4 = true := by
    have := v.hi
    have := v.aligned
    rw [c.dest]
    apply accessValid_of_nat <;> rw [v.dest_add _ (by omega)]
    · unfold MEMORY_BYTES; omega
    · omega
  let u := (s.setReg .x6 ((s.getWord32 (s.getReg .x20 + 16)).zeroExtend 64)).setPC 0x6f7c
  have op : fetch image s = some (.base (.LWU .x6 .x20 16)) :=
    (CodeAt.fetch_at root_at 6 _ rfl s pc).trans rfl
  have op' : fetch image u = some (.base (.LWU .x7 .x20 20)) :=
    (CodeAt.fetch_at root_at 7 _ rfl u rfl).trans rfl
  let t := (u.setReg .x7 ((s.getWord32 (s.getReg .x20 + 20)).zeroExtend 64)).setPC 0x6f80
  have q : ordinaryStep s (.base (.LWU .x6 .x20 16)) = some u := by
    rw [classify_sound (m := .load .wu .x6 .x20 16) rfl,Micro.exec,LoadKind.width,
      if_pos (ok _ (by decide) (by decide)),pc]
    rfl
  have r : ordinaryStep u (.base (.LWU .x7 .x20 20)) = some t := by
    have valid : accessValid (u.getReg .x20 + 20) 4 = true := ok 20 (by decide) (by decide)
    rw [classify_sound (m := .load .wu .x7 .x20 20) rfl,Micro.exec,LoadKind.width,if_pos valid]
    rfl
  refine ⟨t,.step op q (.step op' r (.refl _)),rfl,
    ⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,rfl,?_,?_,⟨rfl,rfl⟩⟩
  · change (s.getWord32 (s.getReg .x20 + 16)).zeroExtend 64 = _
    rw [c.dest,Args.link,show (atByte 0 <<< (2 : Nat)) = 0#64 from rfl,BitVec.add_zero]
  · change (s.getWord32 (s.getReg .x20 + 20)).zeroExtend 64 = _
    rw [c.dest,Args.link,BitVec.add_assoc]; rfl

def tag (s : MachineState) (l r : Word) : Word :=
  (s.getMem (l+16) <<< (40 : Nat)) ||| (s.getMem (r+16) <<< (41 : Nat)) ||| 1280

structure Packet (s t : MachineState) (l r : Word) : Prop where
  tag : t.getMem 0x2000 = Cached.tag s l r
  l0 : t.getMem 0x2010 = s.getMem l
  l1 : t.getMem 0x2018 = s.getMem (l+8)
  r0 : t.getMem 0x2020 = s.getMem r
  r1 : t.getMem 0x2028 = s.getMem (r+8)
  other : ∀ a, a ≠ 0x2000 → (a.toNat < 0x2010 ∨ 0x2030 ≤ a.toNat) → t.getMem a = s.getMem a

private theorem pack (pc : s.pc = 0x6f80) (c : Ready g s) {l r : Word}
    (left : s.getReg .x6 = l) (right : s.getReg .x7 = r) (hl : Half l) (hr : Half r) :
    ∃ t, Steps image s 15 15 t ∧ fetch image t = some (.base .ECALL) ∧
      t.pc = 0x6fbc ∧ Ready g t ∧ Packet s t l r ∧
      WalkRegs s t := by
  have code : CodeAt image 0x6f80 (rootCode.drop 8) := CodeAt.sub root_at 8 16 (by decide)
  have ok : packet.res.obligs s := by
    simp only [Result.obligs,packet.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,left,right,c.src]
    repeat' first | constructor | decide | exact hl.valid _ (by decide) (by decide)
                  | exact hr.valid _ (by decide) (by decide)
  refine ⟨_,symRun_sound packet code s pc ok,symRun_ecall packet code s ok rfl,rfl,
    ⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨rfl,rfl⟩⟩
  case refine_6 =>
    intro a ha hi
    apply Result.toState_getMem_frame
    simp only [packet.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,c.src] <;>
      first | exact ha | (rintro rfl; exact absurd hi (by decide))
  all_goals
    simp only [Result.toState_getMem,packet.res,memEval,Addr.eval,E.eval,BinOp.eval,c.src,left,right]
    rfl

private theorem Half.full {p : Word} (h : Half p) : (p.truncate 32).zeroExtend 64 = p := by
  have := h.hi
  apply BitVec.eq_of_toNat_eq
  change ((p.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

def words (s : MachineState) (g : Args) (l r : Word) : Nat → Word
  | 0 => tag s l r
  | 1 => s.getMem 4320 ||| (g.owner <<< (48 : Nat))
  | 2 => s.getMem l
  | 3 => s.getMem (l+8)
  | 4 => s.getMem r
  | 5 => s.getMem (r+8)
  | _ => 0

def query (s : MachineState) (g : Args) (l r : Word) : Query :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide) (words s g l r)

theorem root_packet_walk (pc : s.pc = 0x6f60) (v : Valid g) (c : Ready g s) {l r : Word}
    (hl : Half l) (hr : Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32) :
    ∃ t, Steps image s 23 23 t ∧ QueryAt image (query s g l r) t ∧
      t.pc = 0x6fbc ∧ Ready g t ∧ Frame s t ∧
      WalkRegs s t := by
  obtain ⟨a,run,p,d,f,pos,zero₁,zero₂,ra⟩ := begin_root pc c
  obtain ⟨b,q,j,e,m,x,y,rb⟩ := read_links p v d
  have same : Frame s b := fun z hz => (congrFun m z).trans (f z hz)
  rw [f.link v (by decide),left,hl.full] at x
  rw [f.link v (by decide),right,hr.full] at y
  obtain ⟨t,w,op,k,h,z,rt⟩ := pack j e x y hl hr
  refine ⟨t,(run.trans q).trans w,⟨op,h.mode,?_,?_⟩,k,h,?_,rt.trans (rb.trans ra)⟩
  · exact hashArgumentsValid_of t 0x2000 0x2040 1 h.src h.len h.dst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine hashInput_eq_mkQuery _ 0x2000 1 (by decide) (words s g l r) h.src h.len
      (by decide) (by decide) ?_
    intro i hi
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    · change t.getMem 0x2000 = tag s l r
      rw [z.tag,tag,tag,same.read hl _ (by decide),same.read hr _ (by decide)]
    · exact (z.other 0x2008 (by decide) (by decide)).trans ((congrFun m _).trans pos)
    · exact z.l0.trans (same l (.inr (by have := hl.lo; omega)))
    · exact z.l1.trans (same.read hl _ (by decide))
    · exact z.r0.trans (same r (.inr (by have := hr.lo; omega)))
    · exact z.r1.trans (same.read hr _ (by decide))
    · exact (z.other 0x2030 (by decide) (by decide)).trans ((congrFun m _).trans zero₁)
    · exact (z.other 0x2038 (by decide) (by decide)).trans ((congrFun m _).trans zero₂)
  · intro a ha
    refine (z.other a ?_ ?_).trans (same a ha)
    · rintro rfl; exact absurd ha (by unfold OutsidePacket; decide)
    · unfold OutsidePacket at ha; omega

theorem root_packet (pc : s.pc = 0x6f60) (v : Valid g) (c : Ready g s) {l r : Word}
    (hl : Half l) (hr : Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32) :
    ∃ t, Steps image s 23 23 t ∧ QueryAt image (query s g l r) t ∧
      t.pc = 0x6fbc ∧ Ready g t ∧ Frame s t ∧
      t.getReg .x26 = s.getReg .x26 := by
  obtain ⟨t,run,query,pc,ready,frame,x⟩ := root_packet_walk pc v c hl hr left right
  exact ⟨t,run,query,pc,ready,frame,x.x26⟩

#print axioms root_packet
end

/-! The kernel reply supplies the two words at the root. The final
loads undo the eleven spills made while entering the menu. -/

section
set_option maxHeartbeats 1600000

def replyCode : List (BitVec 32) :=
  [0x00063683, 0x00863703, 0x01063783, 0x0237f7b3, 0x03879793, 0x00871713,
   0x00875713, 0x00f76733, 0x00da3023, 0x00ea3423, 0x00068793, 0x00070813,
   0x81013303, 0x00653423, 0x05813083, 0x06013183, 0x06813203, 0x07013303,
   0x07813383, 0x08013403, 0x08813483, 0x09013e03, 0x09813e83, 0x0a013f03,
   0x0a813f83, 0x00008067]

theorem reply_at : CodeAt image 0x6fc0 replyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev reduce.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x12))
  let e1 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e2 : E := (.ld e1)
  let e3 : E := (.bin .sll e2 (.c 8#64))
  let e4 : E := (.bin .srl e3 (.c 8#64))
  let e5 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .remu e6 (.reg .x3))
  let e8 : E := (.bin .sll e7 (.c 56#64))
  let e9 : E := (.bin .or e4 e8)
  ⟨⟨{ RegFile.init with r13 := e0, r14 := e9, r15 := e0, r16 := e9 }, [(⟨(some (.reg .x20)), 8#64⟩, e9), (⟨(some (.reg .x20)), 0#64⟩, e0)], [.valid ⟨(some (.reg .x20)), 8#64⟩ 8, .valid ⟨(some (.reg .x20)), 0#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x6ff0#64), .fuel, 12, 15⟩
theorem reduce : (symRun {} (replyCode.take 12) 0x6fc0#64 12) = some reduce.res := by rfl
abbrev restore.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 88#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r1 := e1, r3 := (.ld (.bin .add (.reg .x2) (.c 96#64))), r4 := (.ld (.bin .add (.reg .x2) (.c 104#64))), r6 := (.ld (.bin .add (.reg .x2) (.c 112#64))), r7 := (.ld (.bin .add (.reg .x2) (.c 120#64))), r8 := (.ld (.bin .add (.reg .x2) (.c 128#64))), r9 := (.ld (.bin .add (.reg .x2) (.c 136#64))), r28 := (.ld (.bin .add (.reg .x2) (.c 144#64))), r29 := (.ld (.bin .add (.reg .x2) (.c 152#64))), r30 := (.ld (.bin .add (.reg .x2) (.c 160#64))), r31 := (.ld (.bin .add (.reg .x2) (.c 168#64))) }, [(⟨(some (.reg .x10)), 8#64⟩, (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))))], [.ne ⟨(some (.reg .x2)), 168#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 168#64⟩ 8, .ne ⟨(some (.reg .x2)), 160#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 160#64⟩ 8, .ne ⟨(some (.reg .x2)), 152#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 152#64⟩ 8, .ne ⟨(some (.reg .x2)), 144#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 144#64⟩ 8, .ne ⟨(some (.reg .x2)), 136#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 136#64⟩ 8, .ne ⟨(some (.reg .x2)), 128#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 128#64⟩ 8, .ne ⟨(some (.reg .x2)), 120#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 120#64⟩ 8, .ne ⟨(some (.reg .x2)), 112#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 112#64⟩ 8, .ne ⟨(some (.reg .x2)), 104#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 104#64⟩ 8, .ne ⟨(some (.reg .x2)), 96#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 96#64⟩ 8, .ne ⟨(some (.reg .x2)), 88#64⟩ ⟨(some (.reg .x10)), 8#64⟩, .valid ⟨(some (.reg .x2)), 88#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8]⟩, (.bin .and e1 (.c 0xfffffffffffffffe#64)), .jump, 14, 14⟩
theorem restore : (symRun {noAlias := true} (replyCode.drop 12) 0x6ff0#64 14) = some restore.res := by rfl

def low (a : BitVec 256) := a.extractLsb' 0 64
def high (a : BitVec 256) :=
  ((a.extractLsb' 64 64 <<< (8 : Nat)) >>> (8 : Nat)) |||
    (rv64_remu (a.extractLsb' 128 64) 131 <<< (56 : Nat))

variable {s t u : MachineState} {g : Args} {a : BitVec 256}

private theorem hash_frame (c : Ready g s) (a : BitVec 256) : Frame s (writeHash s a) := by
  intro z hz
  rw [writeHash,c.dst]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hz (by unfold OutsidePacket; decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hz (by unfold OutsidePacket; decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hz (by unfold OutsidePacket; decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hz (by unfold OutsidePacket; decide))]

structure Root (g : Args) (a : BitVec 256) (s : MachineState) : Prop where
  first : s.getMem g.dest = low a
  second : s.getMem (g.dest+8) = high a
  x15 : s.getReg .x15 = low a
  x16 : s.getReg .x16 = high a

private theorem compute (pc : s.pc = 0x6fc0) (v : Valid g) (c : Ready g s)
    (zero : s.getMem 0x2040 = a.extractLsb' 0 64)
    (one : s.getMem 0x2048 = a.extractLsb' 64 64)
    (two : s.getMem 0x2050 = a.extractLsb' 128 64) :
    ∃ t, Steps image s 12 15 t ∧ t.pc = 0x6ff0 ∧ Ready g t ∧ Root g a t ∧
      (∀ z, z ≠ g.dest → z ≠ g.dest+8 → t.getMem z = s.getMem z) ∧
      WalkRegs s t := by
  have code : CodeAt image 0x6fc0 (replyCode.take 12) := CodeAt.sub reply_at 0 12 (by decide)
  have ok : reduce.res.obligs s := by
    simp only [Result.obligs,reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c.dst,c.dest]
    repeat' first | constructor | decide | exact v.dest_valid _ (by decide) (by decide)
  refine ⟨_,symRun_sound reduce code s pc ok,rfl,
    ⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,⟨?_,?_,?_,?_⟩,?_,⟨rfl,rfl⟩⟩
  case refine_5 =>
    intro z a b
    apply Result.toState_getMem_frame
    simp only [reduce.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> simp only [Addr.eval,E.eval,c.dest,BitVec.add_zero] <;> assumption
  all_goals
    have ne : g.dest ≠ g.dest + 8 := by
      intro e
      have h := congrArg BitVec.toNat e
      rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at h
      omega
    simp only [Result.toState_getMem,Result.toState_getReg,reduce.res,RegFile.get,memEval,
      Addr.eval,E.eval,BinOp.eval,c.dst,c.radix,c.dest,BitVec.add_zero,
      show 8#64 = (8 : Word) from rfl,show 16#64 = (16 : Word) from rfl,if_neg ne,if_true,
      show (0x2040 : Word) + 8 = 0x2048 from rfl,
      show (0x2040 : Word) + 16 = 0x2050 from rfl,zero,one,two]
    rfl

private theorem leave (pc : s.pc = 0x6ff0) (c : Ready g s) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = s.getMem 0x1928 &&& ~~~1#64 ∧
      Ports t ∧ regs t = saved s ∧ t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x16 ∧ t.getMem 0x2008 = s.getMem 4320 ∧ Frame s t ∧
      WalkRegs s t := by
  have code : CodeAt image 0x6ff0 (replyCode.drop 12) := CodeAt.sub reply_at 12 14 (by decide)
  have ok : restore.res.obligs s := by
    simp only [Result.obligs,restore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c.state,c.src]
    decide
  refine ⟨_,symRun_sound restore code s pc ok,?_,⟨c.state,c.mode,c.src,c.len,c.dst⟩,
    ?_,rfl,rfl,?_,?_,⟨rfl,rfl⟩⟩
  · simp only [Result.toState_pc,restore.res,E.eval,BinOp.eval,c.state]
    rfl
  · simp only [regs,Result.toState_getReg,restore.res,RegFile.get,E.eval,c.state]
    rfl
  · simp only [Result.toState_getMem,restore.res,memEval,Addr.eval,E.eval,c.src,c.state]
    rfl
  · intro z hz
    apply Result.toState_getMem_frame
    simp only [restore.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x rfl
    simp only [Addr.eval,E.eval,c.src]
    rintro rfl; exact absurd hz (by unfold OutsidePacket; decide)

def Away (g : Args) (z : Word) := z ≠ g.dest ∧ z ≠ g.dest+8

structure Completed (g : Args) (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc = s.getMem 0x1928 &&& ~~~1#64
  ports : Ports t
  regs : Cached.regs t = saved s
  root : Root g a t
  position : t.getMem 0x2008 = s.getMem 4320
  frame : ∀ z, OutsidePacket z → Away g z → t.getMem z = s.getMem z
  x26 : t.getReg .x26 = s.getReg .x26

theorem Valid.low (v : Valid g) (z : Word) (hz : z.toNat < 0x2000) : Away g z := by
  have := v.lo
  constructor
  · rintro rfl; omega
  · rintro rfl
    rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hz
    omega

theorem answer_walk (pc : s.pc = 0x6fbc) (v : Valid g) (c : Ready g s) (a : BitVec 256) :
    ∃ t, Steps image (writeHash s a) 26 29 t ∧ Completed g s t a ∧ t.getReg .x27 = s.getReg .x27 := by
  have start : (writeHash s a).pc = 0x6fc0 := congrArg (· + 4) pc
  have rep : Ready g (writeHash s a) :=
    ⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩
  obtain ⟨u,r,p,h,q,m,ru⟩ := compute (a := a) start v rep (by rw [writeHash,c.dst]; rfl)
    (by rw [writeHash,c.dst]; rfl) (by rw [writeHash,c.dst]; rfl)
  obtain ⟨t,w,k,d,e,x,y,b,f,rt⟩ := leave p h
  have frame (z : Word) (hz : OutsidePacket z) (away : Away g z) : u.getMem z = s.getMem z :=
    (m z away.1 away.2).trans (hash_frame c a z hz)
  have low (z : Word) (hz : z.toNat < 0x2000) : u.getMem z = s.getMem z :=
    frame z (.inl hz) (v.low z hz)
  refine ⟨t,r.trans w,⟨k.trans (congrArg (· &&& ~~~1#64) (low _ (by decide))),
    d,?_,⟨?_,?_,x.trans q.x15,y.trans q.x16⟩,b.trans (low _ (by decide)),
    (fun z hz away => (f z hz).trans (frame z hz away)),rt.x26.trans ru.x26⟩,rt.x27.trans ru.x27⟩
  · rw [e]
    unfold saved
    repeat' rw [low _ (by decide)]
  · exact (f _ (.inr (by have := v.lo; omega))).trans q.first
  · exact (f _ (.inr (by rw [v.dest_add _ (by decide)]; have := v.lo; omega))).trans q.second

theorem answer (pc : s.pc = 0x6fbc) (v : Valid g) (c : Ready g s) (a : BitVec 256) :
    ∃ t, Steps image (writeHash s a) 26 29 t ∧ Completed g s t a := by
  obtain ⟨t,run,done,_⟩ := answer_walk pc v c a
  exact ⟨t,run,done⟩

#print axioms answer
end

/-! Run a complete owner-menu invocation when both half records have
already been cached. The single HASH is the root query. -/

section
set_option maxHeartbeats 900000

variable {s t u : MachineState} {g : Args} {a : BitVec 256}

theorem Clean.read (f : Clean g s t) (v : Valid g) {p : Word} (h : Half p) (k : Word)
    (small : k.toNat ≤ 56) : t.getMem (p+k) = s.getMem (p+k) := by
  have := h.lo
  have := h.hi
  have := v.lo
  apply f
  · right; rw [h.add k small]; omega
  · intro e
    have eq := congrArg BitVec.toNat e
    rw [h.add k small,v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at eq
    omega

theorem Clean.query (f : Clean g s t) (v : Valid g) {l r : Word} (hl : Half l) (hr : Half r) :
    Cached.query t g l r = Cached.query s g l r := by
  have pos := f 4320 (by decide) (by
    intro e
    have eq := congrArg BitVec.toNat e
    rw [show (4320 : Word).toNat = 4320 from rfl,v.dest_add _ (by decide),
      show (16 : Word).toNat = 16 from rfl] at eq
    have := v.lo
    omega)
  have left : t.getMem l = s.getMem l := by
    have e := f.read v hl 0#64 (by decide)
    rw [BitVec.add_zero] at e
    exact e
  have right : t.getMem r = s.getMem r := by
    have e := f.read v hr 0#64 (by decide)
    rw [BitVec.add_zero] at e
    exact e
  unfold Cached.query
  refine congrArg (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide)) ?_
  funext j
  match j with
  | 0 =>
    simp only [words,tag,f.read v hl 16 (by decide),f.read v hr 16 (by decide)]
  | 1 => simp only [words,pos]
  | 2 => exact left
  | 3 => exact f.read v hl _ (by decide)
  | 4 => exact right
  | 5 => exact f.read v hr _ (by decide)
  | _ + 6 => rfl

structure Returned (g : Args) (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  ports : Ports t
  registers : regs t = regs s
  root : Root g a t
  left : t.getWord32 (g.link 0) = (ptr g s 0).truncate 32
  right : t.getWord32 (g.link 1) = (ptr g s 1).truncate 32
  position : t.getMem 0x2008 = s.getMem 4320
  frame : ∀ z : Word, z.toNat < 0x1928 ∨ 0x1980 ≤ z.toNat → OutsidePacket z →
    Away g z → z ≠ g.dest+16 → t.getMem z = s.getMem z
  x26 : t.getReg .x26 = s.getReg .x26

theorem Returned.keeps (h : Returned g s t a) (v : Valid g) : Keeps s t := by
  intro z hz
  have := hz.bounds
  have := v.lo
  have := v.hi
  apply h.frame
  · omega
  · unfold OutsidePacket; omega
  · constructor
    · rintro rfl; omega
    · rintro rfl; rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at *; omega
  · rintro rfl; rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at *; omega

theorem Valid.link_away (v : Valid g) {i : Nat} (hi : i < 2) :
    OutsidePacket (alignToDword (g.link i)) ∧ Away g (alignToDword (g.link i)) := by
  have := v.aligned
  have := v.lo
  have al := alignToDword_toNat (g.link i)
  rw [v.link_nat hi] at al
  refine ⟨.inr (by omega),?_,?_⟩
  · intro e; rw [e] at al; omega
  · intro e; rw [e,v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at al; omega

private theorem combine {z : MachineState} (v : Valid g) (start : Linked g s t)
    (f : Frame t u) (reg : u.getReg .x26 = t.getReg .x26) (done : Completed g u z a) : Returned g s z a := by
  have store := f.saved.trans start.saved
  have ra : u.getMem 0x1928 = s.getReg .x1 := congrArg Prod.fst store
  have links (i : Nat) (hi : i < 2) : z.getWord32 (g.link i) = t.getWord32 (g.link i) := by
    rw [← f.link v hi]
    unfold MachineState.getWord32
    rw [done.frame _ (v.link_away hi).1 (v.link_away hi).2]
  have ne : (4320 : Word) ≠ g.dest+16 := by
    intro e
    have eq := congrArg BitVec.toNat e
    rw [show (4320 : Word).toNat = 4320 from rfl,v.dest_add _ (by decide),
      show (16 : Word).toNat = 16 from rfl] at eq
    have := v.lo
    omega
  refine ⟨done.pc.trans (congrArg (· &&& ~~~1#64) ra),done.ports,done.regs.trans store,
    done.root,(links 0 (by decide)).trans start.left,(links 1 (by decide)).trans start.right,?_,?_,
    done.x26.trans (reg.trans start.x26)⟩
  · exact done.position.trans ((f _ (.inl (by decide))).trans (start.frame _ (by decide) ne))
  · intro p hp outside away other
    exact (done.frame _ outside away).trans ((f _ outside).trans (start.frame _ hp other))

def rootQuery (s : MachineState) : Query :=
  query s (args s) (ptr (args s) s 0) (ptr (args s) s 1)

/-- Both cached halves. The exact cost includes two MULs, the one-block
HASH and a REMU. The continuation begins after the return jump. -/
theorem through_cached (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (args s))
    (left : Hit (args s) s 0) (right : Hit (args s) s 1) (hash : Hash) :
    ∃ u, Returned (args s) s u (hash (rootQuery s)) ∧ ∀ fuel,
      evalWithAnswerFn hash (Riscv.execute image (fuel + 104) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel u)).charge 242 1 := by
  obtain ⟨t,r,linked⟩ := both pc p v left right
  have hl := v.half (show 0 < 2 by decide) s
  have hr := v.half (show 1 < 2 by decide) s
  obtain ⟨z,q,op,j,c,f,reg⟩ := root_packet linked.pc v linked.ready hl hr linked.left linked.right
  have input : hashInput z = rootQuery s := op.input.trans (linked.frame.query v hl hr)
  obtain ⟨u,w,out⟩ := answer j v c (hash (rootQuery s))
  refine ⟨u,combine v linked f reg out,?_⟩
  intro fuel
  rw [show fuel + 104 = fuel + 26 + 1 + (54+23) from rfl,(r.trans q).execute,
    evalWithAnswerFn_map,evaluated_hash_step hash (fuel+26) op.op op.mode op.valid,input,
    charge_charge,w.execute,evalWithAnswerFn_map,charge_charge]
  rfl

#print axioms through_cached
end
end Alias29.U2752.Signer.Scan.Stores.Cached
