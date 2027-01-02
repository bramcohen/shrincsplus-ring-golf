import Alias29RvPath
import Alias29StartBase
import SignImage2752
import WordMem
import MenuChainSpec2752

/-! The half-record miss arm of menu() in generators/sign_image_2752.py.
The two quarter checks differ at the load, quarter number and link
offset. Their miss continuations have distinct return addresses. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000

variable {s t u : MachineState} {o i k j n : Nat}

def missTail : List (BitVec 32) :=
  [0x038b2823,0x020c1c13,0xb3114b83,0x008b9b93,0x00249313,0x00430233,0x00621313,
   0x000443b7,0x00730333,0x02030393,0x00e21213,0x04000e37,0x100e0e13,0x01c20233]

def code : List (BitVec 32) :=
  [0x81013303,0x00831313,0x0e736313,0x00653023,0x00053823,0x00141413,0x00ffb337,
   0x40030313,0x00640433,
   0x00044c03,0x001a9213,0x00020213,0x00500313,0x02430333,0x01830333,0x00631313,
   0x00698b33,0x036fa823,0x038b3383,0x04039063] ++ missTail ++
  [0x170000ef,
   0x00144c03,0x001a9213,0x00120213,0x00500313,0x02430333,0x01830333,0x00631313,
   0x00698b33,0x036faa23,0x038b3383,0x04039063] ++ missTail ++
  [0x108000ef,
   0x030fe303,0x034fe383,0x000f8b13,0xb3014b83,0x008b9b93,0x00f49213,0x00ea9c13,
   0x01820233,0x10020213,0x00000c13,0x0dc000ef]

set_option maxRecDepth 20000 in
theorem code_at : CodeAt image 0x6e30 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def w (x : Nat) := BitVec.ofNat 64 x
def pc (p : Nat) := 0x6e30#64 + w (4*p)
def part (p len : Nat) := (code.drop p).take len

theorem here (p len : Nat) (fits : p+len ≤ 72) : CodeAt image (pc p) (part p len) :=
  CodeAt.sub code_at p len fits

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0xffb400#64), r8 := (.bin .add (.bin .sll (.reg .x8) (.c 1#64)) (.c 0xffb400#64)) }, [(⟨(some (.reg .x10)), 16#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 0#64⟩, (.bin .or (.bin .sll (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))) (.c 8#64)) (.c 231#64)))], [.valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8]⟩, (.c 0x6e54#64), .fuel, 9, 9⟩
theorem init : (symRun {} (part 0 9) (pc 0) 9) = some init.res := by rfl
abbrev index0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x21) (.c 1#64))
  let e1 : E := (.bin .mul (.c 5#64) e0)
  let e2 : E := (.bin .add e1 (.reg .x24))
  let e3 : E := (.bin .sll e2 (.c 6#64))
  let e4 : E := (.bin .add (.reg .x19) e3)
  ⟨⟨{ RegFile.init with r4 := e0, r6 := e3, r22 := e4 }, [(⟨(some (.reg .x31)), 48#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x31) (.c 48#64))) e4))], [.align8 (.reg .x31), .valid ⟨(some (.reg .x31)), 48#64⟩ 4]⟩, (.c 0x6e78#64), .fuel, 8, 11⟩
theorem index0 : (symRun {} (part 10 8) (pc 10) 8) = some index0.res := by rfl
abbrev index1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x21) (.c 1#64))
  let e1 : E := (.bin .add e0 (.c 1#64))
  let e2 : E := (.bin .mul (.c 5#64) e1)
  let e3 : E := (.bin .add e2 (.reg .x24))
  let e4 : E := (.bin .sll e3 (.c 6#64))
  let e5 : E := (.bin .add (.reg .x19) e4)
  ⟨⟨{ RegFile.init with r4 := e1, r6 := e4, r22 := e5 }, [(⟨(some (.reg .x31)), 48#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x31) (.c 48#64))) e5))], [.align8 (.reg .x31), .valid ⟨(some (.reg .x31)), 52#64⟩ 4]⟩, (.c 0x6ee0#64), .fuel, 8, 11⟩
theorem index1 : (symRun {} (part 36 8) (pc 36) 8) = some index1.res := by rfl
abbrev check0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 56#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := e1 }, [], [.valid ⟨(some (.reg .x22)), 56#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x6ebc#64) (.c 0x6e80#64)), .branch, 2, 2⟩
theorem check0 : (symRun {} (part 18 2) (pc 18) 2) = some check0.res := by rfl
abbrev check1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 56#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := e1 }, [], [.valid ⟨(some (.reg .x22)), 56#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x6f24#64) (.c 0x6ee8#64)), .branch, 2, 2⟩
theorem check1 : (symRun {} (part 44 2) (pc 44) 2) = some check1.res := by rfl
abbrev mark0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x22)), 48#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x22) (.c 48#64))) (.reg .x24)))], [.align8 (.reg .x22), .valid ⟨(some (.reg .x22)), 48#64⟩ 4]⟩, (.c 0x6e84#64), .fuel, 1, 1⟩
theorem mark0 : (symRun {} (part 20 1) (pc 20) 1) = some mark0.res := by rfl
abbrev mark1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x22)), 48#64⟩, (.bin (.st .w 0) (.ld (.bin .add (.reg .x22) (.c 48#64))) (.reg .x24)))], [.align8 (.reg .x22), .valid ⟨(some (.reg .x22)), 48#64⟩ 4]⟩, (.c 0x6eec#64), .fuel, 1, 1⟩
theorem mark1 : (symRun {} (part 46 1) (pc 46) 1) = some mark1.res := by rfl
abbrev launch0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 2#64))
  let e1 : E := (.bin .add e0 (.reg .x4))
  let e2 : E := (.bin .sll e1 (.c 6#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x6ebc#64), r4 := (.bin .add (.bin .sll e1 (.c 14#64)) (.c 0x4000100#64)), r6 := (.bin .add e2 (.c 0x44000#64)), r7 := (.bin .add e2 (.c 0x44020#64)), r23 := (.bin .sll (.un (.ld .bu 1) (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffffb30#64)))) (.c 8#64)), r24 := (.bin .sll (.reg .x24) (.c 32#64)), r28 := (.c 0x4000100#64) }, [], [.align8 (.reg .x2), .valid ⟨(some (.reg .x2)), 0xfffffffffffffb31#64⟩ 1]⟩, (.c 0x7028#64), .jump, 14, 14⟩
theorem launch0 : (symRun {} (part 21 14) (pc 21) 14) = some launch0.res := by rfl
abbrev launch1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 2#64))
  let e1 : E := (.bin .add e0 (.reg .x4))
  let e2 : E := (.bin .sll e1 (.c 6#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x6f24#64), r4 := (.bin .add (.bin .sll e1 (.c 14#64)) (.c 0x4000100#64)), r6 := (.bin .add e2 (.c 0x44000#64)), r7 := (.bin .add e2 (.c 0x44020#64)), r23 := (.bin .sll (.un (.ld .bu 1) (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffffb30#64)))) (.c 8#64)), r24 := (.bin .sll (.reg .x24) (.c 32#64)), r28 := (.c 0x4000100#64) }, [], [.align8 (.reg .x2), .valid ⟨(some (.reg .x2)), 0xfffffffffffffb31#64⟩ 1]⟩, (.c 0x7028#64), .jump, 14, 14⟩
theorem launch1 : (symRun {} (part 47 14) (pc 47) 14) = some launch1.res := by rfl
abbrev join.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x31) (.c 48#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r1 := (.c 0x6f50#64), r4 := (.bin .add (.bin .add (.bin .sll (.reg .x9) (.c 15#64)) (.bin .sll (.reg .x21) (.c 14#64))) (.c 0x100#64)), r6 := (.un (.ld .wu 0) e1), r7 := (.un (.ld .wu 4) e1), r22 := (.reg .x31), r23 := (.bin .sll (.un (.ld .bu 0) (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffffb30#64)))) (.c 8#64)), r24 := (.c 0#64) }, [], [.align8 (.reg .x2), .valid ⟨(some (.reg .x2)), 0xfffffffffffffb30#64⟩ 1, .valid ⟨(some (.reg .x31)), 52#64⟩ 4, .align8 (.reg .x31), .valid ⟨(some (.reg .x31)), 48#64⟩ 4]⟩, (.c 0x7028#64), .jump, 11, 11⟩
theorem join : (symRun {} (part 61 11) (pc 61) 11) = some join.res := by rfl

theorem add (x y : Nat) : w x + w y = w (x+y) := bv_ofNat_add _ _
theorem shl (x n : Nat) : w x <<< n = w (x*2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_mul_mod]
theorem byte (x : BitVec 8) : x.zeroExtend 64 = w x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]

def menu (o : Nat) := 0x80000 + 8192*o
def half (o i k : Nat) := w (menu o + 64*(20+25*i+k))
def quarter (o i j n : Nat) := w (menu o + 64*(5*(2*i+j)+n))
def table (k : Nat) := w (0xffb400 + 2*k)
def row (o i j : Nat) := w (0x44000 + 64*(4*o+2*i+j))
def serial (o i j : Nat) := (4*o+2*i+j)*2^14 + (2^26 + 256)
def parent (o i : Nat) := o*2^15 + i*2^14 + 256

def Safe (o : Nat) (a : Word) := a.toNat < 0x2000 ∨ 0x2060 ≤ a.toNat ∧
  (a.toNat < menu o ∨ menu o + 4480 ≤ a.toNat)
def Frame (o : Nat) (s t : MachineState) := ∀ a, Safe o a → t.getMem a = s.getMem a

theorem Frame.trans (f : Frame o s t) (g : Frame o t u) : Frame o s u :=
  fun a ha => (g a ha).trans (f a ha)

/-- Only the left 45 records can be edited on side zero. In particular
the right half flags are still the ones seen on menu entry. -/
def SafeAt (o i : Nat) (a : Word) := Safe o a ∨ i = 0 ∧ menu o + 2880 ≤ a.toNat
def FrameAt (o i : Nat) (s t : MachineState) := ∀ a, SafeAt o i a → t.getMem a = s.getMem a

theorem FrameAt.trans (f : FrameAt o i s t) (g : FrameAt o i t u) : FrameAt o i s u :=
  fun a ha => (g a ha).trans (f a ha)

theorem FrameAt.frame (f : FrameAt o i s t) : Frame o s t := fun a ha => f a (.inl ha)

def scratch := [Reg.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x18,
  .x22,.x23,.x24,.x28,.x29,.x30]

structure Hold (o i : Nat) (s t : MachineState) : Prop where
  reg : RegsPreserved scratch s t
  mem : FrameAt o i s t
  head : t.getMem 0x2000 = s.getMem 0x2000
  pad : t.getMem 0x2010 = s.getMem 0x2010

theorem Hold.trans (f : Hold o i s t) (g : Hold o i t u) : Hold o i s u :=
  ⟨fun r hr => (g.reg r hr).trans (f.reg r hr),f.mem.trans g.mem,g.head.trans f.head,g.pad.trans f.pad⟩

structure Cell (o i : Nat) (x : Word) : Prop where
  owner : o < 64
  aligned : x.toNat%8 = 0
  lo : menu o ≤ x.toNat
  hi : x.toNat+64 ≤ menu o + 4480
  first : i = 0 → x.toNat+64 ≤ menu o + 2880

variable {x a : Word}

theorem Cell.valid (f : Cell o i x) (off : Word) (b : Nat) (h : off.toNat+b ≤ 64)
    (al : off.toNat % b = 0) (size : b = 4 ∨ b = 8) : accessValid (x+off) b = true := by
  obtain ⟨ho,ha,_,hi,_⟩ := f
  unfold menu at hi
  apply accessValid_of_nat <;> rw [BitVec.toNat_add]
  · unfold MEMORY_BYTES; omega
  · rcases size with rfl|rfl <;> omega

theorem Cell.excluded (f : Cell o i x) (off : Word) (hoff : off.toNat < 64) :
    ¬ SafeAt o i (x+off) := by
  obtain ⟨ho,_,lo,hi,hf⟩ := f
  unfold SafeAt Safe
  unfold menu at lo hi hf ⊢
  rw [BitVec.toNat_add]
  omega

theorem half_cell (ho : o < 64) (hi : i < 2) (hk : k < 25) : Cell o i (half o i k) := by
  refine ⟨ho,?_,?_,?_,?_⟩ <;> rw [half,w,bv_ofNat_toNat_of_lt (by unfold menu; omega)] <;>
    unfold menu <;> omega

theorem quarter_cell (ho : o < 64) (hi : i < 2) (hj : j < 2) (hn : n < 5) :
    Cell o i (quarter o i j n) := by
  refine ⟨ho,?_,?_,?_,?_⟩ <;> rw [quarter,w,bv_ofNat_toNat_of_lt (by unfold menu; omega)] <;>
    unfold menu <;> omega

theorem separate (ho : o < 64) (hi : i < 2) (hk : k < 25) (hj : j < 2) (hn : n < 5) :
    (quarter o i j n).toNat + 64 ≤ (half o i k + w 48).toNat := by
  rw [quarter,half,add,w,bv_ofNat_toNat_of_lt (by unfold menu; omega),w,
    bv_ofNat_toNat_of_lt (by unfold menu; omega)]
  omega

theorem indexed (h19 : s.getReg .x19 = w (menu o)) (h21 : s.getReg .x21 = w i)
    (h24 : s.getReg .x24 = w n) (j : Nat) :
    s.getReg .x19 +
      ((w 5 * ((s.getReg .x21 <<< (1:Nat)) + w j) + s.getReg .x24) <<< (6:Nat)) =
      quarter o i j n := by
  rw [h19,h21,h24,shl,pow_one,show i*2 = 2*i by omega,add]
  have mul (x : Nat) : w 5 * w x = w (5*x) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w,BitVec.toNat_mul,BitVec.toNat_ofNat]
    omega
  rw [mul,add,shl,add,quarter,show 2^6 = 64 by decide,Nat.mul_comm _ 64]

#print axioms code_at
#print axioms indexed

/-! Load the two quarter keys and pack their addresses in the half record. -/

variable {hdr : Word}

def nonce (s : MachineState) (k j : Nat) := (s.getByte (table k + w j)).toNat
def degree (s : MachineState) (j : Nat) := (extractByte (s.getMem 5120) j).toNat
def header (s : MachineState) := (s.getMem 4320 <<< (8:Nat)) ||| 231#64

structure Input (o i k : Nat) (s : MachineState) : Prop where
  ho : o < 64
  hi : i < 2
  hk : k < 25
  state : s.getReg .x2 = 0x18d0
  radix : s.getReg .x3 = 131
  mode : s.getReg .x5 = 0
  owner : s.getReg .x9 = w o
  src : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040
  base : s.getReg .x19 = w (menu o)
  side : s.getReg .x21 = w i
  ptr : s.getReg .x31 = half o i k

structure Live (o i k : Nat) (hdr : Word) (s : MachineState) : Prop extends Input o i k s where
  ix : s.getReg .x8 = table k
  head : s.getMem 0x2000 = hdr
  pad : s.getMem 0x2010 = 0

theorem Live.keep (r : Live o i k hdr s) (f : Hold o i s t) : Live o i k hdr t :=
  ⟨⟨r.ho,r.hi,r.hk,(f.reg _ (by decide)).trans r.state,(f.reg _ (by decide)).trans r.radix,
    (f.reg _ (by decide)).trans r.mode,(f.reg _ (by decide)).trans r.owner,
    (f.reg _ (by decide)).trans r.src,(f.reg _ (by decide)).trans r.len,
    (f.reg _ (by decide)).trans r.dst,(f.reg _ (by decide)).trans r.base,
    (f.reg _ (by decide)).trans r.side,(f.reg _ (by decide)).trans r.ptr⟩,
    (f.reg _ (by decide)).trans r.ix,f.head.trans r.head,f.pad.trans r.pad⟩

theorem Frame.degree_eq (f : Frame o s t) (j : Nat) : degree t j = degree s j := by
  rw [degree,degree,f _ (.inl (by decide))]

theorem Frame.nonce_eq (f : Frame o s t) (ho : o < 64) (hk : k < 25) (hj : j < 2) :
    nonce t k j = nonce s k j := by
  rw [nonce,MachineState.getByte,f]
  · rfl
  right
  simp only [alignToDword_toNat,table,w,menu,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem FrameAt.degree_eq (f : FrameAt o i s t) (j : Nat) : degree t j = degree s j :=
  f.frame.degree_eq j

theorem FrameAt.nonce_eq (f : FrameAt o i s t) (ho : o < 64) (hk : k < 25) (hj : j < 2) :
    nonce t k j = nonce s k j := f.frame.nonce_eq ho hk hj

theorem prepare (hp : s.pc = pc 0) (r : Input o i k s) (key : s.getReg .x8 = w k) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = pc 9 ∧ Live o i k (header s) t ∧
      RegsPreserved (.x8 :: scratch) s t ∧ FrameAt o i s t := by
  have a := symRun_sound init (here 0 9 (by decide)) s hp (by
    simp only [Result.obligs,init.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.src]
    decide)
  let t := init.res.toState s
  have set (z : Word) : t.getMem z = if z = 0x2010 then 0 else
      if z = 0x2000 then header s else s.getMem z := by
    simp only [t,Result.toState_getMem,init.res,memEval,Addr.eval,E.eval,BinOp.eval,r.state,r.src,header]
    rfl
  refine ⟨_,a,rfl,⟨⟨r.ho,r.hi,r.hk,r.state,r.radix,r.mode,r.owner,r.src,r.len,r.dst,
    r.base,r.side,r.ptr⟩,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · change (s.getReg .x8 <<< (1:Nat)) + w 0xffb400 = _
    rw [key,shl,pow_one,add,table,show k*2+0xffb400 = 0xffb400+2*k by omega]
  · rw [set,if_neg (by decide),if_pos rfl]
  · rw [set,if_pos rfl]
  · intro z hz
    have small : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat := by
      unfold SafeAt Safe menu at hz
      omega
    rw [set,if_neg (by rintro rfl; exact absurd small (by decide)),
      if_neg (by rintro rfl; exact absurd small (by decide))]

theorem load (hp : s.pc = pc (9+26*j)) (r : Live o i k hdr s) (hj : j < 2) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = pc (10+26*j) ∧ t.getReg .x24 = w (nonce s k j) ∧
      Hold o i s t ∧ t.mem = s.mem := by
  have ok : accessValid (s.getReg .x8 + w j) 1 = true := by
    have hk := r.hk
    rw [r.ix]
    apply accessValid_of_nat <;> simp only [table,w,BitVec.toNat_add,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega
  have a : Steps image s 1 1 ((s.setReg .x24
      ((s.getByte (s.getReg .x8+w j)).zeroExtend 64)).setPC (s.pc+4#64)) := by
    obtain rfl|rfl : j=0 ∨ j=1 := by omega
    · exact Steps.of_lbu (off:=0) (((here 9 1 (by decide)).fetch s hp).trans rfl) ok
    · exact Steps.of_lbu (off:=1) (((here 35 1 (by decide)).fetch s hp).trans rfl) ok
  refine ⟨_,a,?_,?_,⟨?_,fun _ _ => rfl,rfl,rfl⟩,rfl⟩
  · change s.pc+4#64 = _
    rw [hp]
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · change (s.getByte (s.getReg .x8+w j)).zeroExtend 64 = _
    rw [r.ix,byte,nonce]
  · intro x hx
    cases x <;> first | exact absurd hx (by decide) | rfl

def update (j : Nat) := if j = 0 then index0.res else index1.res

def links (o i k : Nat) := half o i k + w 48

theorem changed {x : Word} (c : Cell o i x) {f : Word → Word}
    (r : RegsPreserved scratch s t)
    (m : ∀ a, t.getMem a = if a = x+w 48 then f (s.getMem a) else s.getMem a) :
    Hold o i s t := by
  have out : FrameAt o i s t := by
    intro a ha
    rw [m,if_neg (by rintro rfl; exact c.excluded _ (by decide) ha)]
  have outside (a : Word) (ha : a.toNat < 0x2060) : t.getMem a = s.getMem a := by
    rw [m,if_neg]
    rintro rfl
    obtain ⟨ho,_,lo,hi,_⟩ := c
    unfold menu at lo hi
    rw [BitVec.toNat_add,show (w 48).toNat = 48 by rfl] at ha
    omega
  exact ⟨r,out,outside _ (by decide),outside _ (by decide)⟩

theorem index (hp : s.pc = pc (10+26*j)) (r : Live o i k hdr s) (hj : j < 2)
    (key : s.getReg .x24 = w n) :
    let t := (update j).toState s
    Steps image s 8 11 t ∧ t.pc = pc (18+26*j) ∧ t.getReg .x4 = w (2*i+j) ∧
    t.getReg .x22 = quarter o i j n ∧ t.getReg .x24 = w n ∧ Hold o i s t ∧
    t.getMem (links o i k) = replaceWord32 (s.getMem (links o i k)) j
      ((quarter o i j n).truncate 32) := by
  intro t
  have c := half_cell r.ho r.hi r.hk
  have st : Steps image s 8 11 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound index0 (here 10 8 (by decide)) s hp (by
        simp only [Result.obligs,index0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.ptr,c.aligned,
          true_and]
        exact c.valid _ _ (by decide) (by decide) (by decide))
    · exact symRun_sound index1 (here 36 8 (by decide)) s hp (by
        simp only [Result.obligs,index1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.ptr,c.aligned,
          true_and]
        exact c.valid _ _ (by decide) (by decide) (by decide))
  have x : t.getReg .x22 = quarter o i j n := by
    have eq := indexed r.base r.side key j
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · rw [show w 0 = 0#64 from rfl,BitVec.add_zero] at eq
      exact eq
    · exact eq
  have write (a : Word) : t.getMem a = if a = half o i k + w 48 then
      replaceWord32 (s.getMem a) j ((quarter o i j n).truncate 32) else s.getMem a := by
    rw [← r.ptr,← x]
    have eq : t.getMem a = if a = s.getReg .x31 + w 48 then
        replaceWord32 (s.getMem (s.getReg .x31 + w 48)) j ((t.getReg .x22).truncate 32)
        else s.getMem a := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [eq]
    split
    · next h => rw [h]
    · rfl
  refine ⟨st,?_,?_,x,?_,changed c (f:=fun a => replaceWord32 a j
    ((quarter o i j n).truncate 32)) ?_ write,?_⟩
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · change s.getReg .x21 <<< (1:Nat) = _
      rw [r.side,shl,pow_one,Nat.mul_comm,Nat.add_zero]
    · change (s.getReg .x21 <<< (1:Nat)) + w 1 = _
      rw [r.side,shl,pow_one,Nat.mul_comm,add]
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact key
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact SymState.regsPreserved (st:=index0.res.st) rfl _ _
    · exact SymState.regsPreserved (st:=index1.res.st) rfl _ _
  · rw [write,if_pos (show links o i k = half o i k + w 48 from rfl)]

#print axioms prepare
#print axioms index

/-! Run the two quarter decisions. -/

variable {q : Hash}

def Chains (q : Hash) := ∀ {s hdr base d n dst}, MenuChain.Ready s hdr base d n dst →
  ∃ t pair, PaidSign.Piece image q (Eq t) s 8 ∧ MenuChain.Done s t hdr dst pair

def Path (q : Hash) (s t : MachineState) (b : Nat) := PaidSign.Piece image q (Eq t) s b

theorem Path.steps {a b : Nat} (p : Steps image s a b t) : Path q s t 0 :=
  ⟨_,.steps p (.next rfl)⟩

theorem Path.trans {a b : Nat} (p : Path q s t a) (g : Path q t u b) : Path q s u (a+b) := by
  refine PaidSign.Piece.bind p ?_
  rintro _ rfl
  exact g

theorem Cell.span (c : Cell o i x) : MenuChain.Span x 64 ∧ 0x2060 ≤ x.toNat := by
  obtain ⟨ho,al,lo,hi,_⟩ := c
  unfold menu at lo hi
  exact ⟨⟨al,by omega⟩,by omega⟩

theorem Live.ports (r : Live o i k hdr s) : MenuChain.Ports s hdr :=
  ⟨r.radix,r.mode,r.src,r.len,r.dst,r.head,r.pad⟩

theorem after_call {pair : MenuChain.Triple × MenuChain.Triple}
    (c : Cell o i x) (p : MenuChain.Ports s hdr) (r : MenuChain.Done s t hdr x pair) :
    Hold o i s t := by
  refine ⟨?_,?_,r.ports.header.trans p.header.symm,r.ports.pad.trans p.pad.symm⟩
  · intro a ha
    exact r.regs a (by cases a <;> first | exact absurd ha (by decide) | decide)
  · intro a ha
    apply r.frame
    · unfold SafeAt Safe menu at ha; unfold MenuChain.Outside; omega
    · obtain ⟨_,_,lo,hi,hf⟩ := c
      unfold SafeAt Safe at ha
      unfold menu at lo hi hf ha
      omega

private def test (j : Nat) := if j = 0 then check0.res else check1.res
private def mark (j : Nat) := if j = 0 then mark0.res else mark1.res
private def launch (j : Nat) := if j = 0 then launch0.res else launch1.res

structure Quarter (o i k j n : Nat) (hdr : Word) (s : MachineState) : Prop
    extends Live o i k hdr s where
  pos : s.getReg .x4 = w (2*i+j)
  dstQ : s.getReg .x22 = quarter o i j n
  key : s.getReg .x24 = w n
  hj : j < 2
  hn : n < 5

theorem Quarter.cell (x : Quarter o i k j n hdr s) : Cell o i (quarter o i j n) :=
  quarter_cell x.ho x.hi x.hj x.hn

private theorem probe (r : Quarter o i k j n hdr s) (hp : s.pc = pc (18+26*j)) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = (if s.getMem (quarter o i j n + 56) = 0 then pc (20+26*j) else pc (35+26*j)) ∧
      Quarter o i k j n hdr t ∧ Hold o i s t ∧ t.mem = s.mem := by
  let t := (test j).toState s
  have hj := r.hj
  have a : Steps image s 2 2 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound check0 (here 18 2 (by decide)) s hp (by
        change accessValid (s.getReg .x22 + 56#64) 8 = true
        rw [r.dstQ]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
    · exact symRun_sound check1 (here 44 2 (by decide)) s hp (by
        change accessValid (s.getReg .x22 + 56#64) 8 = true
        rw [r.dstQ]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
  have hold : Hold o i s t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact ⟨SymState.regsPreserved (st:=check0.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
    · exact ⟨SymState.regsPreserved (st:=check1.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  refine ⟨_,a,?_,⟨r.toLive.keep hold,?_,?_,?_,hj,r.hn⟩,hold,?_⟩
  · have p : t.pc = if !(s.getMem (s.getReg .x22 + 56) == 0) then pc (35+26*j)
        else pc (20+26*j) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [p,r.dstQ]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  all_goals
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals first | exact r.pos | exact r.dstQ | exact r.key | rfl

private theorem save (r : Quarter o i k j n hdr s) (hp : s.pc = pc (20+26*j)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = pc (21+26*j) ∧ Quarter o i k j n hdr t ∧
      Hold o i s t ∧ t.getMem (links o i k) = s.getMem (links o i k) ∧
      extractWord32 (t.getMem (quarter o i j n + w 48)) 0 = (w n).truncate 32 := by
  let t := (mark j).toState s
  have hj := r.hj
  have a : Steps image s 1 1 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound mark0 (here 20 1 (by decide)) s hp (by
        simp only [Result.obligs,mark0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dstQ,
          r.cell.aligned,true_and]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
    · exact symRun_sound mark1 (here 46 1 (by decide)) s hp (by
        simp only [Result.obligs,mark1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.dstQ,
          r.cell.aligned,true_and]
        exact r.cell.valid _ _ (by decide) (by decide) (by decide))
  have write (x : Word) : t.getMem x = if x = quarter o i j n+w 48 then
      replaceWord32 (s.getMem x) 0 ((w n).truncate 32) else s.getMem x := by
    rw [← r.dstQ,← r.key]
    have eq : t.getMem x = if x = s.getReg .x22 + w 48 then
        replaceWord32 (s.getMem (s.getReg .x22 + w 48)) 0 ((s.getReg .x24).truncate 32)
        else s.getMem x := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [eq]
    split
    · next h => rw [h]
    · rfl
  have h : Hold o i s t := by
    refine changed r.cell (f:=fun x => replaceWord32 x 0 ((w n).truncate 32)) ?_ write
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact SymState.regsPreserved (st:=mark0.res.st) rfl _ _
    · exact SymState.regsPreserved (st:=mark1.res.st) rfl _ _
  refine ⟨_,a,?_,⟨r.toLive.keep h,?_,?_,?_,hj,r.hn⟩,h,?_,?_⟩
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.pos
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.dstQ
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.key
  · rw [write,if_neg]
    have apart : (quarter o i j n).toNat + 64 ≤ (links o i k).toNat :=
      separate r.ho r.hi r.hk r.hj r.hn
    intro e
    rw [e,BitVec.toNat_add,show (w 48).toNat = 48 by rfl] at apart
    omega
  · rw [write,if_pos rfl]
    exact (extractWord32_replaceWord32_same _ _).1

theorem degreeLoad (r : s.getReg .x2 = 0x18d0) (j : Nat) :
    (extractByte (s.getMem (s.getReg .x2 + 18446744073709550384#64)) j).zeroExtend 64
      <<< (8:Nat) = w (256*degree s j) := by
  rw [r,show (0x18d0 : Word) + 18446744073709550384#64 = 5120 from rfl,
    byte,shl,degree,Nat.mul_comm]
  rfl

private theorem start (r : Quarter o i k j n hdr s) (hp : s.pc = pc (21+26*j))
    (hd : degree s 1 ≤ 7) :
    ∃ t, Steps image s 14 14 t ∧ MenuChain.Ready t hdr (serial o i j) (degree s 1) n
      (quarter o i j n) ∧ t.getReg .x1 = pc (35+26*j) ∧ Hold o i s t ∧ t.mem = s.mem := by
  let t := (launch j).toState s
  have hj := r.hj
  have a : Steps image s 14 14 t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact symRun_sound launch0 (here 21 14 (by decide)) s hp (by
        simp only [Result.obligs,launch0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state]
        decide)
    · exact symRun_sound launch1 (here 47 14 (by decide)) s hp (by
        simp only [Result.obligs,launch1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state]
        decide)
  have hold : Hold o i s t := by
    obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact ⟨SymState.regsPreserved (st:=launch0.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
    · exact ⟨SymState.regsPreserved (st:=launch1.res.st) rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  have z : (s.getReg .x9 <<< (2:Nat)) + s.getReg .x4 = w (4*o+2*i+j) := by
    rw [r.owner,r.pos,shl,add,show o*2^2+(2*i+j) = 4*o+2*i+j by omega]
  have left : t.getReg .x6 = row o i j := by
    have e : t.getReg .x6 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (6:Nat))
        + w 0x44000 := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,row,show (4*o+2*i+j)*2^6 + 0x44000 = 0x44000+64*(4*o+2*i+j) by omega]
  have right : t.getReg .x7 = row o i j + w 32 := by
    have e : t.getReg .x7 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (6:Nat))
        + w 0x44020 := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,row,add,show (4*o+2*i+j)*2^6 + 0x44020 = 0x44000+64*(4*o+2*i+j)+32 by omega]
  have ho := r.ho
  have hi := r.hi
  refine ⟨_,a,⟨?_,?_,(r.toLive.keep hold).ports,?_,?_,r.cell.span.1,r.cell.span.2,
    ?_,?_,?_,?_,hd,?_⟩,?_,hold,?_⟩
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    · exact show (pc 35).toNat % 2 = 0 by decide
    · exact show (pc 61).toNat % 2 = 0 by decide
  · rw [left]
    simp only [MenuChain.Span,row,w,BitVec.toNat_ofNat]
    omega
  · rw [right]
    simp only [MenuChain.Span,row,w,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact r.dstQ
  · have e : t.getReg .x4 = (((s.getReg .x9 <<< (2:Nat)) + s.getReg .x4) <<< (14:Nat))
        + w (2^26+256) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,z,shl,add,serial]
    rfl
  · unfold serial; omega
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals exact degreeLoad r.state 1
  · have e : t.getReg .x24 = s.getReg .x24 <<< (32:Nat) := by
      obtain rfl | rfl : j=0 ∨ j=1 := by omega
      all_goals rfl
    rw [e,r.key,shl]
    rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl
  · obtain rfl | rfl : j=0 ∨ j=1 := by omega
    all_goals rfl

private theorem resolve (chains : Chains q) (r : Quarter o i k j n hdr s)
    (hp : s.pc = pc (18+26*j)) (hd : degree s 1 ≤ 7) :
    ∃ t b, (b = 0 ∨ b = 8) ∧ Path q s t b ∧ t.pc = pc (35+26*j) ∧ Hold o i s t ∧
      t.getMem (links o i k) = s.getMem (links o i k) ∧
      t.getMem (quarter o i j n + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ra,ha,ma⟩ := probe r hp
  split at pa
  next miss =>
    obtain ⟨b,eb,pb,rb,hb,mb,_⟩ := save ra pa
    have db : degree b 1 ≤ 7 := by rw [(ha.trans hb).mem.degree_eq]; exact hd
    obtain ⟨c,ec,ready,ret,hc,mc⟩ := start rb pb db
    obtain ⟨t,pair,seg,out⟩ := chains ready
    have h := after_call r.cell ready.ports out
    refine ⟨t,8,.inr rfl,(Path.steps ((ea.trans eb).trans ec)).trans seg,out.pc.trans ret,
      ((ha.trans hb).trans hc).trans h,?_,?_⟩
    · have apart : (quarter o i j n).toNat+64 ≤ (links o i k).toNat :=
        separate r.ho r.hi r.hk r.hj r.hn
      have lo := r.cell.span.2
      rw [out.frame _ (Or.inr (by omega)) (Or.inr apart)]
      have first : a.getMem (links o i k) = s.getMem (links o i k) := by
        rw [MachineState.getMem,ma]; rfl
      have second : c.getMem (links o i k) = b.getMem (links o i k) := by
        rw [MachineState.getMem,mc]; rfl
      exact second.trans (mb.trans first)
    · rw [out.flag]; decide
  next hit =>
    refine ⟨a,0,.inl rfl,.steps ea,pa,ha,?_,?_⟩
    · rw [MachineState.getMem,ma]; rfl
    · rw [MachineState.getMem,ma]; exact hit

theorem quarterCall (chains : Chains q) (r : Live o i k hdr s)
    (hp : s.pc = pc (9+26*j)) (hj : j < 2) (key : nonce s k j = n) (hn : n < 5)
    (hd : degree s 1 ≤ 7) :
    ∃ t b, (b = 0 ∨ b = 8) ∧ Path q s t b ∧ t.pc = pc (35+26*j) ∧ Hold o i s t ∧
      t.getMem (links o i k) = replaceWord32 (s.getMem (links o i k)) j
        ((quarter o i j n).truncate 32) ∧ t.getMem (quarter o i j n + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,key',ha,ma⟩ := load hp r hj
  rw [key] at key'
  obtain ⟨eb,pb,pos,dst,key'',hb,mb⟩ := index pa (r.keep ha) hj key'
  have g := ha.trans hb
  have qtr : Quarter o i k j n hdr ((update j).toState a) :=
    ⟨r.keep g,pos,dst,key'',hj,hn⟩
  obtain ⟨t,b,c,seg,pt,ht,out,flag⟩ := resolve chains qtr pb (by rw [g.mem.degree_eq]; exact hd)
  refine ⟨_,b,c,?_,pt,g.trans ht,out.trans (mb.trans ?_),flag⟩
  · simpa only [Nat.zero_add] using (Path.steps (ea.trans eb)).trans seg
  · rw [MachineState.getMem,ma]; rfl

#print axioms quarterCall

/-! Read both links and run the half chain. -/

variable {y : Word}

def Points (o i k : Nat) (s : MachineState) (x y : Word) :=
  extractWord32 (s.getMem (links o i k)) 0 = x.truncate 32 ∧
  extractWord32 (s.getMem (links o i k)) 1 = y.truncate 32

theorem Cell.load32 (c : Cell o i x) : (x.truncate 32).zeroExtend 64 = x := by
  have lim := c.span.1.2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem halfCall (chains : Chains q) (r : Live o i k hdr s) (hp : s.pc = pc 61)
    (hd : degree s 0 ≤ 7) (cx : Cell o i x) (cy : Cell o i y) (p : Points o i k s x y) :
    ∃ t, Path q s t 8 ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧ Points o i k t x y ∧
      t.getMem (half o i k + 56) = 131 := by
  have c := half_cell r.ho r.hi r.hk
  have a := symRun_sound join (here 61 11 (by decide)) s hp (by
    simp only [Result.obligs,join.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.state,r.ptr,c.aligned,
      true_and]
    repeat' first | apply And.intro | exact c.valid _ _ (by decide) (by decide) (by decide) | decide)
  let u := join.res.toState s
  have hold : Hold o i s u := ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl,rfl,rfl⟩
  have left : u.getReg .x6 = x := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 0).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.1,cx.load32]
  have right : u.getReg .x7 = y := by
    change (extractWord32 (s.getMem (s.getReg .x31+w 48)) 1).zeroExtend 64 = _
    rw [r.ptr,← show links o i k = half o i k + w 48 from rfl,p.2,cy.load32]
  have ready : MenuChain.Ready u hdr (parent o i) (degree s 0) 0 (half o i k) := by
    refine ⟨rfl,(show (0x6f50 : Word).toNat % 2 = 0 by decide),(r.keep hold).ports,?_,?_,c.span.1,c.span.2,r.ptr,?_,?_,
      degreeLoad r.state 0,hd,rfl⟩
    · rw [left]
      exact ⟨cx.aligned,by have := cx.span.1.2; omega⟩
    · rw [right]
      exact ⟨cy.aligned,by have := cy.span.1.2; omega⟩
    · change (s.getReg .x9 <<< (15:Nat)) + (s.getReg .x21 <<< (14:Nat)) + w 256 =
        w (parent o i)
      rw [r.owner,r.side,shl,shl,add,add,parent]
    · have := r.ho
      have := r.hi
      unfold parent
      omega
  obtain ⟨t,pair,b,out⟩ := chains ready
  have f := after_call c ready.ports out
  refine ⟨_,(Path.steps a).trans b,out.pc,hold.trans f,?_,out.flag⟩
  have l : t.getMem (links o i k) = s.getMem (links o i k) := out.links
  rw [Points,l]
  exact p

def left (s : MachineState) (o i k : Nat) := quarter o i 0 (nonce s k 0)
def right (s : MachineState) (o i k : Nat) := quarter o i 1 (nonce s k 1)

structure Filled (o i k : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x6f50
  regs : RegsPreserved (.x8 :: scratch) s t
  frame : Frame o s t
  precise : FrameAt o i s t
  head : t.getMem 0x2000 = header s
  pad : t.getMem 0x2010 = 0
  links : Points o i k t (left s o i k) (right s o i k)
  flag : t.getMem (half o i k + 56) = 131

theorem fill (chains : Chains q) (r : Input o i k s) (hp : s.pc = 0x6e30)
    (key : s.getReg .x8 = w k)
    (hn : ∀ j < 2, nonce s k j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    ∃ t b, (b = 8 ∨ b = 16 ∨ b = 24) ∧ Path q s t b ∧ Filled o i k s t := by
  obtain ⟨a,ea,pa,ra,ga,ma⟩ := prepare hp r key
  obtain ⟨b,l,bl,eb,pb,hb,mb,_⟩ := quarterCall chains ra pa (j:=0) (by decide)
    (ma.nonce_eq r.ho r.hk (by decide)) (hn _ (by decide))
    (by rw [ma.degree_eq];exact hd _ (by decide))
  have f := ma.trans hb.mem
  obtain ⟨c,m,cm,ec,pc',hc,mc,_⟩ := quarterCall chains (ra.keep hb) pb (j:=1) (by decide)
    (f.nonce_eq r.ho r.hk (by decide)) (hn _ (by decide))
    (by rw [f.degree_eq];exact hd _ (by decide))
  have p : Points o i k c (left s o i k) (right s o i k) := by
    rw [Points,mc,mb]
    exact ⟨(extractWord32_replaceWord32_other _ _).2.trans (extractWord32_replaceWord32_same _ _).1,
      (extractWord32_replaceWord32_same _ _).2⟩
  have h := hb.trans hc
  have g := ma.trans h.mem
  obtain ⟨t,et,pt,ht,links,flag⟩ := halfCall chains (ra.keep h) pc'
    (by rw [g.degree_eq];exact hd _ (by decide))
    (quarter_cell r.ho r.hi (show 0<2 by decide) (hn _ (by decide)))
    (quarter_cell r.ho r.hi (show 1<2 by decide) (hn _ (by decide))) p
  have both := h.trans ht
  refine ⟨_,_,?_,(((Path.steps ea).trans eb).trans ec).trans et,
    pt,?_,(ma.trans both.mem).frame,ma.trans both.mem,both.head.trans ra.head,both.pad.trans ra.pad,links,flag⟩
  · omega
  · intro a ha
    exact (both.reg a (fun h => ha (List.mem_cons_of_mem _ h))).trans (ga a ha)

theorem piece (chains : Chains q) (r : Input o i k s) (hp : s.pc = 0x6e30)
    (key : s.getReg .x8 = w k)
    (hn : ∀ j < 2, nonce s k j < 5) (hd : ∀ j < 2, degree s j ≤ 7) :
    PaidSign.Piece image q (Filled o i k s) s 24 := by
  obtain ⟨t,b,h,path,out⟩ := fill chains r hp key hn hd
  have run : PaidSign.Piece image q (Filled o i k s) s (b+0) := by
    refine PaidSign.Piece.bind path ?_
    rintro _ rfl
    exact ⟨0,.next out⟩
  obtain ⟨_,fixed⟩ := run
  exact ⟨_,fixed.weaken (by omega) le_rfl⟩

#print axioms halfCall
#print axioms fill
#print axioms piece
end Alias29.U2752.Signer.MenuMiss
