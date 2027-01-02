import SignStoreBounds
import WordMem

/-! State for the 2,752-byte owner's menu and address bounds for
both sides. The table entry is an arbitrary byte. -/
namespace Alias29.U2752.Signer.Scan.Stores.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000
section
set_option maxHeartbeats 260000

structure Args where
  dest : Word
  owner : Word
  off : Word

def args (s : MachineState) : Args := ⟨s.getReg .x8,s.getReg .x14,s.getReg .x13⟩

structure Valid (g : Args) : Prop where
  lo : 0x104000 ≤ g.dest.toNat
  hi : g.dest.toNat + 32 ≤ 0x800000
  aligned : g.dest.toNat % 8 = 0
  owner : g.owner.toNat < 64
  off : g.off.toNat < 32*616

def Args.base (g : Args) : Word := (g.owner <<< (13 : Nat)) + 0x80000
def Args.table (g : Args) (i : Nat) := (g.off >>> (4 : Nat)) + 0xffb400 + atByte i
def Args.link (g : Args) (i : Nat) := g.dest + (atByte i <<< (2 : Nat)) + 16
def Args.half (g : Args) (i : Nat) (b : BitVec 8) :=
  g.base + ((25 * atByte i + b.zeroExtend 64 + 20) <<< (6 : Nat))
def ptr (g : Args) (s : MachineState) (i : Nat) := g.half i (s.getByte (g.table i))

structure Ports (s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  mode : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040

structure Ready (g : Args) (s : MachineState) : Prop extends Ports s where
  radix : s.getReg .x3 = 131
  owner : s.getReg .x9 = g.owner
  base : s.getReg .x19 = g.base
  dest : s.getReg .x20 = g.dest

structure Side (g : Args) (i : Nat) (s : MachineState) : Prop extends Ready g s where
  side : s.getReg .x21 = atByte i
  table : s.getReg .x25 = g.table i

def regs (s : MachineState) :=
  (s.getReg .x1,s.getReg .x3,s.getReg .x4,s.getReg .x6,s.getReg .x7,s.getReg .x8,
   s.getReg .x9,s.getReg .x28,s.getReg .x29,s.getReg .x30,s.getReg .x31)

def saved (s : MachineState) :=
  (s.getMem 0x1928,s.getMem 0x1930,s.getMem 0x1938,s.getMem 0x1940,s.getMem 0x1948,
   s.getMem 0x1950,s.getMem 0x1958,s.getMem 0x1960,s.getMem 0x1968,s.getMem 0x1970,
   s.getMem 0x1978)

variable {g : Args} {s t : MachineState} {i : Nat}

theorem Valid.dest_add (v : Valid g) (k : Word) (small : k.toNat ≤ 32) :
    (g.dest + k).toNat = g.dest.toNat + k.toNat := by
  have := v.hi
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem Valid.dest_valid (v : Valid g) (k : Word) (lim : k.toNat ≤ 24) (al : k.toNat % 8 = 0) :
    accessValid (g.dest + k) 8 = true := by
  have := v.hi
  have := v.aligned
  apply accessValid_of_nat <;> rw [v.dest_add k (by omega)]
  · unfold MEMORY_BYTES; omega
  · omega

theorem Valid.table_nat (v : Valid g) (hi : i < 2) :
    (g.table i).toNat = g.off.toNat / 16 + 0xffb400 + i := by
  have := v.off
  rw [Args.table,atByte,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,show (0xffb400 : Word).toNat = 0xffb400 from rfl,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show g.off.toNat/2^4+0xffb400 < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

theorem Valid.link_nat (v : Valid g) (hi : i < 2) :
    (g.link i).toNat = g.dest.toNat + 4*i + 16 := by
  have := v.hi
  have offset : (atByte i <<< (2 : Nat)).toNat = 4*i := by
    rw [atByte,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Args.link,BitVec.toNat_add,BitVec.toNat_add,offset,show (16 : Word).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (show g.dest.toNat+4*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem Valid.half_nat (v : Valid g) (hi : i < 2) (b : BitVec 8) :
    (g.half i b).toNat = 0x80000 + g.owner.toNat*8192 + (25*i+b.toNat+20)*64 := by
  have bound := v.owner
  have base : g.base.toNat = 0x80000 + g.owner.toNat*8192 := by
    rw [Args.base,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      show (0x80000 : Word).toNat = 0x80000 from rfl,
      Nat.mod_eq_of_lt (show g.owner.toNat * 2^13 < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have mul : (25 * atByte i).toNat = 25 * i := by
    rw [BitVec.toNat_mul,atByte,BitVec.toNat_ofNat,show (25 : Word).toNat = 25 from rfl,
      Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  have x : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have plus : (25 * atByte i + b.zeroExtend 64 + 20).toNat = 25*i+b.toNat+20 := by
    rw [BitVec.toNat_add,BitVec.toNat_add,mul,x,show (20 : Word).toNat = 20 from rfl,
      Nat.mod_eq_of_lt (show 25*i+b.toNat < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rw [Args.half,BitVec.toNat_add,base,BitVec.toNat_shiftLeft,plus,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show (25*i+b.toNat+20)*2^6 < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

structure Half (p : Word) : Prop where
  lo : 0x80000 ≤ p.toNat
  hi : p.toNat + 64 ≤ 0x104000
  aligned : p.toNat % 8 = 0

theorem Valid.half (v : Valid g) (hi : i < 2) (s : MachineState) : Half (ptr g s i) := by
  have := v.owner
  constructor <;> rw [ptr,v.half_nat hi] <;> omega

theorem Half.add {p : Word} (v : Half p) (k : Word) (small : k.toNat ≤ 56) :
    (p+k).toNat = p.toNat + k.toNat := by
  have := v.hi
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem Half.valid {p : Word} (v : Half p) (k : Word) (lim : k.toNat ≤ 56) (al : k.toNat % 8 = 0) :
    accessValid (p+k) 8 = true := by
  have := v.hi
  have := v.aligned
  apply accessValid_of_nat <;> rw [v.add k lim]
  · unfold MEMORY_BYTES; omega
  · omega
end

/-! Save the 11 live registers and prepare the side lookup. -/

section
set_option maxHeartbeats 1700000

def enterCode : List (BitVec 32) :=
  [0x04113c23, 0x06313023, 0x06413423, 0x06613823, 0x06713c23, 0x08813023,
   0x08913423, 0x09c13823, 0x09d13c23, 0x0be13023, 0x0bf13423, 0x00040a13,
   0x00070493, 0x00d49993, 0x00080337, 0x006989b3, 0x0046dc93, 0x00ffb337,
   0x40030313, 0x006c8cb3, 0x08300193, 0x00000a93]

def sideCode : List (BitVec 32) :=
  [0x000cc403, 0x01900313, 0x03530333, 0x00830333, 0x01430313, 0x00631313,
   0x00698fb3, 0x002a9393, 0x007a03b3, 0x01f3a823, 0x038fb303, 0x12031263]

def nextCode : List (BitVec 32) := [0x001a8a93, 0x001c8c93, 0x002ab313, 0xea0312e3]

theorem first_at : CodeAt image 0x6da8 (enterCode ++ sideCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem side_at : CodeAt image 0x6e00 sideCode := CodeAt.sub first_at 22 12 (by decide)

theorem next_at : CodeAt image 0x6f50 nextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev enter.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r6 := (.c 0xffb400#64), r9 := (.reg .x14), r19 := (.bin .add (.bin .sll (.reg .x14) (.c 13#64)) (.c 0x80000#64)), r20 := (.reg .x8), r21 := (.c 0#64), r25 := (.bin .add (.bin .srl (.reg .x13) (.c 4#64)) (.c 0xffb400#64)) }, [(⟨(some (.reg .x2)), 168#64⟩, (.reg .x31)), (⟨(some (.reg .x2)), 160#64⟩, (.reg .x30)), (⟨(some (.reg .x2)), 152#64⟩, (.reg .x29)), (⟨(some (.reg .x2)), 144#64⟩, (.reg .x28)), (⟨(some (.reg .x2)), 136#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 128#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 120#64⟩, (.reg .x7)), (⟨(some (.reg .x2)), 112#64⟩, (.reg .x6)), (⟨(some (.reg .x2)), 104#64⟩, (.reg .x4)), (⟨(some (.reg .x2)), 96#64⟩, (.reg .x3)), (⟨(some (.reg .x2)), 88#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 168#64⟩ 8, .valid ⟨(some (.reg .x2)), 160#64⟩ 8, .valid ⟨(some (.reg .x2)), 152#64⟩ 8, .valid ⟨(some (.reg .x2)), 144#64⟩ 8, .valid ⟨(some (.reg .x2)), 136#64⟩ 8, .valid ⟨(some (.reg .x2)), 128#64⟩ 8, .valid ⟨(some (.reg .x2)), 120#64⟩ 8, .valid ⟨(some (.reg .x2)), 112#64⟩ 8, .valid ⟨(some (.reg .x2)), 104#64⟩ 8, .valid ⟨(some (.reg .x2)), 96#64⟩ 8, .valid ⟨(some (.reg .x2)), 88#64⟩ 8]⟩, (.c 0x6e00#64), .fuel, 22, 22⟩
theorem enter : (symRun {} enterCode 0x6da8#64 22) = some enter.res := by rfl
abbrev index.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.c 25#64) (.reg .x21))
  let e1 : E := (.bin .add e0 (.reg .x8))
  let e2 : E := (.bin .add e1 (.c 20#64))
  let e3 : E := (.bin .sll e2 (.c 6#64))
  ⟨⟨{ RegFile.init with r6 := e3, r7 := (.bin .add (.reg .x20) (.bin .sll (.reg .x21) (.c 2#64))), r31 := (.bin .add (.reg .x19) e3) }, [], []⟩, (.c 0x6e24#64), .fuel, 8, 11⟩
theorem index : (symRun {} ((sideCode.drop 1).take 8) 0x6e04#64 8) = some index.res := by rfl
abbrev check.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x31) (.c 56#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r6 := e1 }, [], [.valid ⟨(some (.reg .x31)), 56#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x6f50#64) (.c 0x6e30#64)), .branch, 2, 2⟩
theorem check : (symRun {} ((sideCode.drop 10).take 2) 0x6e28#64 2) = some check.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x21) (.c 1#64))
  let e1 : E := (.bin .sltu e0 (.c 2#64))
  ⟨⟨{ RegFile.init with r6 := e1, r21 := e0, r25 := (.bin .add (.reg .x25) (.c 1#64)) }, [], []⟩, (.ite .ne e1 (.c 0#64) (.c 0x6e00#64) (.c 0x6f60#64)), .branch, 4, 4⟩
theorem advance : (symRun {} nextCode 0x6f50#64 4) = some advance.res := by rfl

variable {s : MachineState}

/-- The tree walk keeps the twin indicator and the divisor used for
the next parent reduction live across every part of the menu. -/
structure WalkRegs (s t : MachineState) : Prop where
  x26 : t.getReg .x26 = s.getReg .x26
  x27 : t.getReg .x27 = s.getReg .x27

theorem WalkRegs.trans {s t u : MachineState} (b : WalkRegs t u) (a : WalkRegs s t) :
    WalkRegs s u := ⟨b.x26.trans a.x26,b.x27.trans a.x27⟩

theorem prepare_walk (pc : s.pc = 0x6da8) (p : Ports s) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = 0x6e00 ∧ Side (args s) 0 t ∧
      saved t = regs s ∧ (∀ a : Word, a.toNat < 0x1928 ∨ 0x1980 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      WalkRegs s t := by
  have code : CodeAt image 0x6da8 enterCode := CodeAt.sub first_at 0 22 (by decide)
  have ok : enter.res.obligs s := by
    simp only [Result.obligs,enter.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.state]
    decide
  refine ⟨_,symRun_sound enter code s pc ok,rfl,
    ⟨⟨⟨p.state,p.mode,p.src,p.len,p.dst⟩,rfl,rfl,rfl,rfl⟩,rfl,?_⟩,?_,?_,⟨rfl,rfl⟩⟩
  · unfold Args.table
    rw [show atByte 0 = 0#64 from rfl,BitVec.add_zero]
    rfl
  · simp only [saved,Result.toState_getMem,enter.res,memEval,Addr.eval,E.eval,p.state]
    rfl
  · intro a ha
    apply Result.toState_getMem_frame
    simp only [enter.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp only [Addr.eval,E.eval,p.state] <;> rintro rfl <;> exact absurd ha (by decide)

theorem prepare (pc : s.pc = 0x6da8) (p : Ports s) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = 0x6e00 ∧ Side (args s) 0 t ∧
      saved t = regs s ∧ (∀ a : Word, a.toNat < 0x1928 ∨ 0x1980 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      t.getReg .x26 = s.getReg .x26 := by
  obtain ⟨t,r,pc,c,saved,f,x⟩ := prepare_walk pc p
  exact ⟨t,r,pc,c,saved,f,x.x26⟩

end

/-! Each side writes one 32-bit link in the root's shared doubleword.
The second link has an unaligned base for LD, so use the SW rule
directly. A zero half flag stops here at the uncached path. -/

section
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {i : Nat} {g : Args}

def Write (g : Args) (i : Nat) (s t : MachineState) : Prop :=
  t.mem = (s.setWord32 (g.link i) ((ptr g s i).truncate 32)).mem

theorem Write.word (w : Write g i s t) :
    t.getWord32 (g.link i) = (ptr g s i).truncate 32 := by
  have r := WordMem.getWord32_setWord32_same s (g.link i) ((ptr g s i).truncate 32)
  unfold Write at w
  unfold MachineState.getWord32 MachineState.getMem at r ⊢
  rw [w]; exact r

theorem Write.other (w : Write g i s t) (v : Valid g) (hi : i < 2)
    (a : Word) (ha : a ≠ g.dest + 16) : t.getMem a = s.getMem a := by
  have align : alignToDword (g.link i) = g.dest + 16 := by
    have := v.aligned
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,v.link_nat hi,v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl]
    omega
  have eq : t.getMem a = (s.setWord32 (g.link i) ((ptr g s i).truncate 32)).getMem a :=
    congrFun w a
  rw [eq,WordMem.setWord32_eq,align,MachineState.getMem_setMem_ne ha]

private theorem calculate (pc : s.pc = 0x6e00) (v : Valid g) (c : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 9 12 t ∧ t.pc = 0x6e24 ∧ Side g i t ∧ t.mem = s.mem ∧
      t.getReg .x31 = ptr g s i ∧ t.getReg .x7 + 16 = g.link i ∧
      t.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64 ∧
      WalkRegs s t := by
  have ok : accessValid (s.getReg .x25 + signExtend12 0) 1 = true := by
    have e : s.getReg .x25 + signExtend12 0 = g.table i := c.table ▸ BitVec.add_zero _
    have := v.off
    rw [e]
    apply accessValid_of_nat
    · rw [v.table_nat hi]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have r := Steps.of_lbu (rd := .x8) (rs1 := .x25) (off := 0)
    ((CodeAt.fetch_at side_at 0 _ rfl s pc).trans rfl) ok
  let u := (s.setReg .x8 ((s.getByte (s.getReg .x25 + signExtend12 0)).zeroExtend 64)).setPC (s.pc+4)
  have up : u.pc = 0x6e04 := congrArg (· + 4) pc
  have q := symRun_sound index (CodeAt.sub side_at 1 8 (by decide)) u up trivial
  have byte : u.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64 := by
    change (s.getByte (s.getReg .x25 + 0#64)).zeroExtend 64 = _
    rw [BitVec.add_zero,c.table]
  refine ⟨_,r.trans q,rfl,
    ⟨⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,c.side,c.table⟩,
    rfl,?_,?_,byte,⟨rfl,rfl⟩⟩
  · change s.getReg .x19 + ((25 * s.getReg .x21 + u.getReg .x8 + 20) <<< (6 : Nat)) = _
    rw [byte,c.base,c.side]; rfl
  · change s.getReg .x20 + (s.getReg .x21 <<< (2 : Nat)) + 16 = _
    rw [c.dest,c.side]; rfl

private theorem store_link (pc : s.pc = 0x6e24) (v : Valid g) (hi : i < 2)
    (link : s.getReg .x7 + 16 = g.link i) :
    Steps image s 1 1 ((s.setWord32 (g.link i) ((s.getReg .x31).truncate 32)).setPC 0x6e28) := by
  have op : fetch image s = some (.base (.SW .x7 .x31 16)) :=
    (CodeAt.fetch_at side_at 9 _ rfl s pc).trans rfl
  have ok : accessValid (g.link i) 4 = true := by
    have := v.hi
    have := v.aligned
    apply accessValid_of_nat <;> rw [v.link_nat hi]
    · unfold MEMORY_BYTES; omega
    · omega
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .store .w .x7 .x31 16) rfl, Micro.exec,link,StoreKind.width,if_pos ok,pc]
  rfl

theorem side_walk (pc : s.pc = 0x6e00) (v : Valid g) (c : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 12 15 t ∧
      t.pc = (if s.getMem (ptr g s i + 56) = 0 then 0x6e30 else 0x6f50) ∧ Side g i t ∧
      Write g i s t ∧ t.getReg .x31 = ptr g s i ∧
      t.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64 ∧
      WalkRegs s t := by
  obtain ⟨u,r,p,k,m,x,y,b,reg⟩ := calculate pc v c hi
  have q := store_link p v hi y
  let z := (u.setWord32 (g.link i) ((u.getReg .x31).truncate 32)).setPC 0x6e28
  have w : Write g i s z := by
    unfold Write z
    rw [x]
    simp only [WordMem.setWord32_eq,MachineState.setPC,MachineState.setMem,MachineState.getMem,m]
  have half := v.half hi s
  have ok : check.res.obligs z := by
    change accessValid (u.getReg .x31 + 56) 8 = true
    rw [x]; exact half.valid _ (by decide) (by decide)
  have last := symRun_sound check (CodeAt.sub side_at 10 2 (by decide)) z rfl ok
  refine ⟨_,(r.trans q).trans last,?_,
    ⟨⟨⟨k.state,k.mode,k.src,k.len,k.dst⟩,k.radix,k.owner,k.base,k.dest⟩,k.side,k.table⟩,
    w,x,b,⟨reg.x26,reg.x27⟩⟩
  have ne : ptr g s i + 56 ≠ g.dest + 16 := by
    intro e
    have h := congrArg BitVec.toNat e
    rw [half.add _ (by decide),v.dest_add _ (by decide),show (56 : Word).toNat = 56 from rfl,
      show (16 : Word).toNat = 16 from rfl] at h
    have := half.hi
    have := v.lo
    omega
  change (if z.getMem (u.getReg .x31 + 56) != 0 then 0x6f50 else 0x6e30) = _
  simp only [x,w.other v hi _ ne,bne_iff_ne]
  by_cases eq : s.getMem (ptr g s i + 56) = 0
  · rw [if_neg (not_not.mpr eq),if_pos eq]
  · rw [if_pos eq,if_neg eq]

theorem side (pc : s.pc = 0x6e00) (v : Valid g) (c : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 12 15 t ∧
      t.pc = (if s.getMem (ptr g s i + 56) = 0 then 0x6e30 else 0x6f50) ∧ Side g i t ∧
      Write g i s t ∧ t.getReg .x31 = ptr g s i ∧
      t.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64 ∧
      t.getReg .x26 = s.getReg .x26 := by
  obtain ⟨t,r,pc,c,w,x,y,keep⟩ := side_walk pc v c hi
  exact ⟨t,r,pc,c,w,x,y,keep.x26⟩

theorem next_walk (pc : s.pc = 0x6f50) (c : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if i = 0 then 0x6e00 else 0x6f60) ∧
      Side g (i+1) t ∧ t.mem = s.mem ∧
      WalkRegs s t := by
  refine ⟨_,symRun_sound advance next_at s pc trivial,?_,
    ⟨⟨⟨c.state,c.mode,c.src,c.len,c.dst⟩,c.radix,c.owner,c.base,c.dest⟩,?_,?_⟩,rfl,⟨rfl,rfl⟩⟩
  · simp only [Result.toState_pc,advance.res,E.eval,BinOp.eval,CmpOp.eval,c.side]
    obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  · change s.getReg .x21 + 1 = _
    rw [c.side,atByte,atByte,BitVec.ofNat_add]; rfl
  · change s.getReg .x25 + 1 = _
    rw [c.table,Args.table,Args.table,atByte,atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

#print axioms side

theorem next (pc : s.pc = 0x6f50) (c : Side g i s) (hi : i < 2) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if i = 0 then 0x6e00 else 0x6f60) ∧
      Side g (i+1) t ∧ t.mem = s.mem ∧
      t.getReg .x26 = s.getReg .x26 := by
  obtain ⟨t,r,pc,c,m,x⟩ := next_walk pc c hi
  exact ⟨t,r,pc,c,m,x.x26⟩

end

/-! Both hit flags are read from the initial visit state. The second
SW updates the high half of the word containing the first link. -/

section
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {g : Args} {i : Nat}

def Clean (g : Args) (s t : MachineState) := ∀ a : Word,
  (a.toNat < 0x1928 ∨ 0x1980 ≤ a.toNat) → a ≠ g.dest + 16 → t.getMem a = s.getMem a

def Hit (g : Args) (s : MachineState) (i : Nat) := s.getMem (ptr g s i + 56) ≠ 0

theorem Clean.ptr_eq (f : Clean g s t) (v : Valid g) (hi : i < 2) :
    ptr g t i = ptr g s i := by
  have high : 0xffb3f8 ≤ (alignToDword (g.table i)).toNat := by
    rw [alignToDword_toNat,v.table_nat hi]
    omega
  unfold ptr MachineState.getByte
  rw [f _ (.inr (by omega))]
  intro e
  rw [e,v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at high
  have := v.hi
  omega

theorem Clean.hit (f : Clean g s t) (v : Valid g) (hi : i < 2) (hit : Hit g s i) :
    Hit g t i := by
  have half := v.half hi s
  have a := half.lo
  have b := half.hi
  unfold Hit
  rw [f.ptr_eq v hi,f]
  · exact hit
  · right
    rw [half.add _ (by decide),show (56 : Word).toNat = 56 from rfl]
    omega
  · intro e
    have d := congrArg BitVec.toNat e
    rw [half.add _ (by decide),v.dest_add _ (by decide),show (56 : Word).toNat = 56 from rfl,
      show (16 : Word).toNat = 16 from rfl] at d
    have := v.lo
    omega

theorem Write.saved (w : Write g i s t) (v : Valid g) (hi : i < 2) :
    Cached.saved t = Cached.saved s := by
  have low (a : Word) (ha : a.toNat < 0x2000) : t.getMem a = s.getMem a := by
    apply w.other v hi
    rintro rfl
    rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at ha
    have := v.lo
    omega
  unfold Cached.saved
  repeat' rw [low _ (by decide)]

private theorem step (pc : s.pc = 0x6e00) (v : Valid g) (c : Side g i s)
    (hi : i < 2) (hit : Hit g s i) :
    ∃ t, Steps image s 16 19 t ∧ t.pc = (if i = 0 then 0x6e00 else 0x6f60) ∧
      Side g (i+1) t ∧ Write g i s t ∧
      t.getReg .x26 = s.getReg .x26 := by
  obtain ⟨u,r,p,k,w,_,_,a⟩ := side pc v c hi
  obtain ⟨t,q,e,d,m,b⟩ := next (p.trans (if_neg hit)) k hi
  exact ⟨t,r.trans q,e,d,m.trans w,b.trans a⟩

theorem first_survives (v : Valid g) (w : Write g 1 t u) :
    u.getWord32 (g.link 0) = t.getWord32 (g.link 0) := by
  have := v.aligned
  have a := v.link_nat (show 0 < 2 by decide)
  have b := v.link_nat (show 1 < 2 by decide)
  have ne : g.link 1 ≠ g.link 0 := fun e => by rw [e] at b; omega
  have k := WordMem.getWord32_setWord32_ne t (g.link 1) (g.link 0)
    ((ptr g t 1).truncate 32) (by omega) (by omega) ne
  unfold Write at w
  unfold MachineState.getWord32 MachineState.getMem at k ⊢
  rw [w]
  exact k

structure Linked (g : Args) (s t : MachineState) : Prop where
  pc : t.pc = 0x6f60
  ready : Ready g t
  saved : Cached.saved t = regs s
  left : t.getWord32 (g.link 0) = (ptr g s 0).truncate 32
  right : t.getWord32 (g.link 1) = (ptr g s 1).truncate 32
  frame : Clean g s t
  x26 : t.getReg .x26 = s.getReg .x26

theorem both (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (args s))
    (left : Hit (args s) s 0) (right : Hit (args s) s 1) :
    ∃ t, Steps image s 54 60 t ∧ Linked (args s) s t := by
  obtain ⟨a,r,e,c,y,m,regA⟩ := prepare pc p
  have f : Clean (args s) s a := fun z hz _ => m z hz
  obtain ⟨b,q,j,d,w,regB⟩ := step e v c (by decide) (f.hit v (by decide) left)
  have k : Clean (args s) s b := fun z hz ne => (w.other v (by decide) z ne).trans (m z hz)
  obtain ⟨t,u,o,g,z,regT⟩ := step (s := b) (j.trans rfl) v d (by decide) (k.hit v (by decide) right)
  refine ⟨_,(r.trans q).trans u,o.trans rfl,g.toReady,
    (z.saved v (by decide)).trans ((w.saved v (by decide)).trans y),?_,?_,?_,regT.trans (regB.trans regA)⟩
  · rw [first_survives v z,w.word,f.ptr_eq v (by decide)]
  · rw [z.word,k.ptr_eq v (by decide)]
  · exact fun a ha ne => (z.other v (by decide) a ne).trans (k a ha ne)

#print axioms both
end
end Alias29.U2752.Signer.Scan.Stores.Cached
