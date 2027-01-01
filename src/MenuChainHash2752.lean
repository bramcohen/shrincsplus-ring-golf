import MenuChainCode2752

/-! Request words, replies, and the first and subsequent HASH paths. -/

namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {im : Image}

section

variable {s t : MachineState} {hdr dest tag : Word} {base d nonce : Nat} {x y : Triple}

structure Prepared (s t : MachineState) (hdr tag : Word) (x y : Triple) : Prop where
  ports : Ports t hdr
  input : hashInput t = query hdr tag x y
  frame : Scratch s t

private theorem prepared (p : Ports s hdr) (r : RegsPreserved clobbered s t)
    (frame : Scratch s t)
    (buf : ∀ j < 8, t.getMem (0x2000#64 + w (8*j)) = packet hdr tag x y j) :
    Prepared s t hdr tag x y := by
  have q : Ports t hdr :=
    ⟨(r _ (by decide)).trans p.radix, (r _ (by decide)).trans p.op,
     (r _ (by decide)).trans p.src, (r _ (by decide)).trans p.len,
     (r _ (by decide)).trans p.dst, buf 0 (by decide), buf 2 (by decide)⟩
  exact ⟨q, hashInput_eq_mkQuery t 0x2000 1 le_rfl (packet hdr tag x y)
    q.src q.len (by decide) (by decide) buf, frame⟩

set_option maxHeartbeats 2500000 in
theorem pair (inst : CodeAt im 28712 code) (h : Ready s hdr base d nonce dest) :
    ∃ t, Steps im s 31 31 t ∧ t.pc = 28836 ∧
      Prepared s t hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7)) ∧
      RegsPreserved clobbered s t ∧ t.getReg .x28 = pairTag base nonce ∧
      t.getReg .x29 = serial base d ∧ t.getReg .x30 = dest+24 := by
  have valid : pairPrep.res.obligs s := by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, pairPrep.res, h.ports.src]
    repeat' first | constructor | decide
    all_goals first
      | exact h.left.valid (k := 0) (by decide) (by decide)
      | exact h.left.valid (k := 8) (by decide) (by decide)
      | exact h.left.valid (k := 16) (by decide) (by decide)
      | exact h.right.valid (k := 0) (by decide) (by decide)
      | exact h.right.valid (k := 8) (by decide) (by decide)
      | exact h.right.valid (k := 16) (by decide) (by decide)
  have sub : CodeAt im 28712 (part 0 31) := CodeAt.sub inst 0 31 (by decide)
  have run := symRun_sound pairPrep sub s h.pc valid
  let t := pairPrep.res.toState s
  have r : RegsPreserved clobbered s t := SymState.regsPreserved rfl s _
  have tag : s.getReg .x4 + s.getReg .x24 + 1792#64 = pairTag base nonce := by
    rw [h.serial, h.tag, bv_ofNat_add, bv_ofNat_add, pairTag, show base+nonce*2^32+1792 = base+1792+nonce*2^32 by omega]
  refine ⟨t, run, rfl, prepared h.ports r ?_ ?_, r, tag, ?_, ?_⟩
  · intro z hz
    apply Result.toState_getMem_frame
    intro kv mem
    simp only [pairPrep.res, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [Addr.eval, E.eval, h.ports.src]; rintro rfl; exact absurd hz (by unfold Outside; decide))
  · intro j hj
    interval_cases j <;> simp [t,Result.toState_getMem,pairPrep.res,memEval,Addr.eval,E.eval,
      BinOp.eval,h.ports.src,tag,packet,load,w] <;> first | exact h.ports.header | exact h.ports.pad
  · change s.getReg .x4 + s.getReg .x23 = _
    rw [h.serial, h.wanted, bv_ofNat_add]
    rfl
  · change s.getReg .x22 + 24#64 = _
    rw [h.out]
    rfl

theorem unary (inst : CodeAt im 28712 code) (pc : s.pc = 28888) (p : Ports s hdr) (cur : Current s x)
    (next : s.getReg .x28 + (-256#64) = tag) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = 28944 ∧ Prepared s t hdr tag x zero ∧
      RegsPreserved smallRegs s t ∧ t.getReg .x28 = tag := by
  have valid : unaryPrep.res.obligs s := by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, unaryPrep.res, p.src]
    decide
  have sub : CodeAt im 28888 (part 44 14) := CodeAt.sub inst 44 14 (by decide)
  have run := symRun_sound unaryPrep sub s pc valid
  let t := unaryPrep.res.toState s
  have r : RegsPreserved smallRegs s t := SymState.regsPreserved rfl s _
  refine ⟨t, run, rfl, prepared p (r.mono (by decide)) ?_ ?_, r, next⟩
  · intro z hz
    apply Result.toState_getMem_frame
    intro kv mem
    simp only [unaryPrep.res, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [Addr.eval, E.eval, p.src]; rintro rfl; exact absurd hz (by unfold Outside; decide))
  · intro j hj
    have delta : s.getReg .x28 + 0xffffffffffffff00#64 = tag := next
    interval_cases j <;> simp [t,Result.toState_getMem,unaryPrep.res,memEval,Addr.eval,E.eval,
      BinOp.eval,p.src,cur.lo,cur.mid,cur.hi,delta,packet,zero,w] <;> first | exact p.header | exact p.pad

end

section

/-- A terminating interval. Counts are instructions, one-block queries
and cycles excluding the per-query charge. -/
inductive Path (q : Hash) : MachineState → Nat → Nat → Nat → MachineState → Prop where
  | steps {s t n c} (run : Steps image s n c t) : Path q s n 0 c t
  | request {s} (op : fetch image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1) :
      Path q s 1 1 0 (writeHash s (q (hashInput s)))
  | trans {s t u i j b d c e} (first : Path q s i b c t) (last : Path q t j d e u) :
      Path q s (i+j) (b+d) (c+e) u

/-- Ordered requests and exact instruction, one-block query and ordinary
cycle counts for a terminating interval. -/
inductive Traced (im : Image) (q : Hash) :
    MachineState → Nat → Nat → Nat → MachineState → List Query → Prop where
  | steps {s t n c} (run : Steps im s n c t) : Traced im q s n 0 c t []
  | request {s} (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1) :
      Traced im q s 1 1 0 (writeHash s (q (hashInput s))) [hashInput s]
  | trans {s t u i j b d c e xs ys} (first : Traced im q s i b c t xs)
      (last : Traced im q t j d e u ys) :
      Traced im q s (i+j) (b+d) (c+e) u (xs ++ ys)

variable {q : Hash} {s t u : MachineState} {hdr dest tag : Word}
  {base nonce d n b c : Nat} {x y : Triple}

theorem Path.fixed (path : Path q s n b c t) : FixedSegment image q (Eq t) s b c := by
  induction path with
  | steps run => exact .steps run (.next rfl)
  | request op mode valid one =>
    simpa only [one, Nat.add_zero] using (FixedSegment.hash op mode valid
      (FixedSegment.next (h := q) (post := Eq _) rfl))
  | trans _ _ left right =>
    refine left.bind ?_
    rintro _ rfl
    exact right

theorem Path.cost {i j k : Nat} (path : Path q s n b c t)
    (a : n = i) (r : b = j) (z : c = k) : Path q s i j k t := by
  rwa [← a, ← r, ← z]

variable {xs : List Query}

theorem Traced.toPath (path : Traced image q s n b c t xs) : Path q s n b c t := by
  induction path with
  | steps run => exact .steps run
  | request op mode valid one => exact .request op mode valid one
  | trans _ _ left right => exact left.trans right

theorem Traced.cost {i j k : Nat} (path : Traced im q s n b c t xs)
    (a : n = i) (r : b = j) (z : c = k) : Traced im q s i j k t xs := by
  rwa [← a, ← r, ← z]

structure Reply (s t : MachineState) (hdr : Word) (a : BitVec 256) : Prop where
  ports : Ports t hdr
  frame : Scratch s t
  regs : ∀ r, t.getReg r = s.getReg r
  pc : t.pc = s.pc+4
  lo : t.getMem 0x2040 = a.extractLsb' 0 64
  mid : t.getMem 0x2048 = a.extractLsb' 64 64
  hi : t.getMem 0x2050 = a.extractLsb' 128 64

private theorem reply (p : Ports s hdr) (a : BitVec 256) :
    Reply s (writeHash s a) hdr a := by
  have keep (z : Word) (away : z.toNat < 0x2040 ∨ 0x2060 ≤ z.toNat) :
      (writeHash s a).getMem z = s.getMem z := by
    simp only [writeHash, MachineState.getMem_setPC, MachineState.writeWords, p.dst]
    repeat rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd away (by decide))]
  refine ⟨⟨p.radix, p.op, p.src, p.len, p.dst, (keep _ (by decide)).trans p.header,
      (keep _ (by decide)).trans p.pad⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro z hz
    exact keep z (by unfold Outside at hz; omega)
  · intro r
    cases r <;> rfl
  all_goals
    simp only [writeHash, MachineState.getMem_setPC, MachineState.writeWords, p.dst]
    repeat first
      | exact MachineState.getMem_setMem_eq
      | rw [MachineState.getMem_setMem_ne (by decide)]

theorem call (q : Hash) (p : Prepared s t hdr tag x y) (op : fetch im t = some (.base .ECALL)) :
    ∃ u, Traced im q t 1 1 0 u [query hdr tag x y] ∧ Reply t u hdr (q (query hdr tag x y)) := by
  have valid : hashArgumentsValid t = true :=
    hashArgumentsValid_of _ 0x2000 0x2040 1 p.ports.src p.ports.len p.ports.dst le_rfl
      (by decide) (by decide) (by decide) (by decide)
  rw [← p.input]
  exact ⟨_, .request op p.ports.op valid (by rw [p.input]; rfl), reply p.ports _⟩

theorem mod131 (x : Word) : rv64_remu x 131#64 = w (x.toNat % 131) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ (by decide)]
  exact (bv_ofNat_toNat_of_lt (n := x.toNat % 131) (by omega)).symm

theorem low_tag (bound : base+1792 < 2^32) :
    (pairTag base nonce <<< (32 : Nat)) >>> (32 : Nat) = serial base 7 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ _ (by decide), pairTag, serial,
    BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt (by omega)]
  omega

end

section

variable {s t : MachineState} {hdr dest tag : Word}
  {base nonce d n : Nat} {x : Triple} {a : BitVec 256}

structure AtDegree (s : MachineState) (hdr dest : Word) (base d n : Nat) (x : Triple) : Prop where
  pc : s.pc = 28988
  even : (s.getReg .x1).toNat % 2 = 0
  ports : Ports s hdr
  record : Span dest 64
  apart : 0x2060 ≤ dest.toNat
  out : s.getReg .x22 = dest
  initial : s.getReg .x4 = w base
  bound : base + 1792 < 2^32
  stop : s.getReg .x29 = serial base d
  slot : s.getReg .x30 = dest+24
  degree : d ≤ 7
  count : n ≤ 7
  pos : s.getReg .x28 = serial base n
  cur : Current s x

private theorem radix (x : Word) : rv64_remu x 131#64 = w (x.toNat % 131) := mod131 x

private theorem readPair (inst : CodeAt im 28712 code) (rep : Reply s t hdr a) (pc : t.pc = 28840)
    (h28 : t.getReg .x28 = pairTag base nonce) (bd : base+1792 < 2^32) :
    ∃ u, Steps im t 12 15 u ∧ u.pc = 28988 ∧ Current u (unpack a) ∧
      u.getReg .x28 = serial base 7 ∧ RegsPreserved smallRegs t u ∧ u.mem = t.mem := by
  have valid : pairRead.res.obligs t := by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, pairRead.res, rep.ports.dst]
    decide
  have sub : CodeAt im 28840 (part 32 12) := CodeAt.sub inst 32 12 (by decide)
  have steps := symRun_sound pairRead sub t pc valid
  refine ⟨_, steps, rfl, ?_, ?_, SymState.regsPreserved rfl t _, rfl⟩
  · have r0 : t.getMem 0x2040#64 = a.extractLsb' 0 64 := rep.lo
    have r1 : t.getMem 0x2048#64 = a.extractLsb' 64 64 := rep.mid
    have r2 : t.getMem 0x2050#64 = a.extractLsb' 128 64 := rep.hi
    constructor <;> simp [Result.toState_getReg,pairRead.res,RegFile.get,E.eval,BinOp.eval,
      rep.ports.dst,rep.ports.radix,r0,r1,r2,unpack,radix]
  · change (t.getReg .x28 <<< (32 : Nat)) >>> (32 : Nat) = _
    rw [h28, low_tag bd]

private theorem readUnary (inst : CodeAt im 28712 code) (rep : Reply s t hdr a) (pc : t.pc = 28948) :
    ∃ u, Steps im t 10 13 u ∧ u.pc = 28988 ∧ Current u (unpack a) ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15] t u ∧ u.mem = t.mem := by
  have valid : unaryRead.res.obligs t := by
    simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, unaryRead.res, rep.ports.dst]
    decide
  have sub : CodeAt im 28948 (part 59 10) := CodeAt.sub inst 59 10 (by decide)
  have steps := symRun_sound unaryRead sub t pc valid
  refine ⟨_, steps, rfl, ?_, ?_, rfl⟩
  · have r0 : t.getMem 0x2040#64 = a.extractLsb' 0 64 := rep.lo
    have r1 : t.getMem 0x2048#64 = a.extractLsb' 64 64 := rep.mid
    have r2 : t.getMem 0x2050#64 = a.extractLsb' 128 64 := rep.hi
    constructor <;> simp [Result.toState_getReg,unaryRead.res,RegFile.get,E.eval,BinOp.eval,
      rep.ports.dst,rep.ports.radix,r0,r1,r2,unpack,radix]
  · intro r hr
    by_cases eq : r = .x3
    · subst r
      exact rep.ports.radix.symm
    · have keep : RegsPreserved [.x3,.x6,.x7,.x13,.x14,.x15] t (unaryRead.res.toState t) :=
        SymState.regsPreserved rfl t _
      exact keep r (fun m => (List.mem_cons.mp m).elim eq hr)

theorem Ports.move {rs : List Reg} (p : Ports s hdr) (r : RegsPreserved rs s t)
    (sub : ∀ i ∈ rs, i ∈ clobbered)
    (mem : t.getMem 0x2000 = s.getMem 0x2000) (pad : t.getMem 0x2010 = s.getMem 0x2010) :
    Ports t hdr := by
  have keep := r.mono sub
  exact ⟨(keep _ (by decide)).trans p.radix, (keep _ (by decide)).trans p.op,
    (keep _ (by decide)).trans p.src, (keep _ (by decide)).trans p.len,
    (keep _ (by decide)).trans p.dst, mem.trans p.header, pad.trans p.pad⟩

def firstQuery (s : MachineState) (hdr : Word) (base nonce : Nat) :=
  query hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7))

def initial (q : Hash) (s : MachineState) (hdr : Word) (base nonce : Nat) :=
  absorb q hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7))

theorem start (inst : CodeAt im 28712 code) (q : Hash) (h : Ready s hdr base d nonce dest) :
    ∃ u, Traced im q s 44 1 46 u [firstQuery s hdr base nonce] ∧
      AtDegree u hdr dest base d 7 (initial q s hdr base nonce) ∧
      Scratch s u ∧ RegsPreserved clobbered s u := by
  obtain ⟨t, prep, pc, p, regs, tag, stop, slot⟩ := pair inst h
  obtain ⟨v, hash, rep⟩ := call q p ((CodeAt.fetch_at inst 31 _ rfl t pc).trans decode_ecall)
  have outpc : v.pc = 28840 := by rw [rep.pc, pc]; rfl
  obtain ⟨u, step, done, cur, pos, keep, mem⟩ :=
    readPair inst rep outpc ((rep.regs _).trans tag) h.bound
  have ports := rep.ports.move keep (by decide) (congrFun mem _) (congrFun mem _)
  have tail : RegsPreserved smallRegs t u := fun i hi => (keep i hi).trans (rep.regs i)
  have all := regs.trans tail (c := clobbered) (fun _ h => h) (by decide)
  refine ⟨u, ((Traced.steps prep).trans hash).trans (.steps step), ?_,
    (p.frame.trans rep.frame).trans (fun z _ => congrFun mem z), all⟩
  exact ⟨done, by rw [all _ (by decide)]; exact h.even, ports, h.record, h.apart,
    (all _ (by decide)).trans h.out, (all _ (by decide)).trans h.serial, h.bound,
    (tail _ (by decide)).trans stop, (tail _ (by decide)).trans slot, h.degree,
    le_rfl, pos, cur⟩

theorem onward (inst : CodeAt im 28712 code) (q : Hash) (h : AtDegree s hdr dest base d (n+1) x)
    (pc : t.pc = 28888) (ports : Ports t hdr) (same : ∀ r, t.getReg r = s.getReg r) :
    ∃ u, Traced im q t 25 1 27 u [query hdr (serial base n) x zero] ∧
      AtDegree u hdr dest base d n (absorb q hdr (serial base n) x zero) ∧
      Scratch t u ∧ RegsPreserved smallRegs t u := by
  have now : Current t x := ⟨(same _).trans h.cur.lo, (same _).trans h.cur.mid,
    (same _).trans h.cur.hi⟩
  have delta : t.getReg .x28 + (-256#64) = serial base n := by
    rw [same, h.pos, serial, Nat.mul_succ, ← Nat.add_assoc, w, BitVec.ofNat_add (base+256*n) 256,
      BitVec.add_assoc, show (256#64 : Word) + (-256#64) = 0#64 by decide]
    exact BitVec.add_zero _
  obtain ⟨v, prep, callpc, p, regs, tag⟩ := unary inst pc ports now delta
  obtain ⟨b, hash, rep⟩ := call q p ((CodeAt.fetch_at inst 58 _ rfl v callpc).trans decode_ecall)
  have outpc : b.pc = 28948 := by rw [rep.pc, callpc]; rfl
  obtain ⟨u, step, done, cur, keep, mem⟩ := readUnary inst rep outpc
  have ports' := rep.ports.move keep (by decide) (congrFun mem _) (congrFun mem _)
  have all : RegsPreserved smallRegs t u := by
    intro i hi
    exact (keep i (by intro m; exact hi ((by decide : ∀ j ∈ [Reg.x6,.x7,.x13,.x14,.x15],
      j ∈ smallRegs) i m))).trans ((rep.regs i).trans (regs i hi))
  have ok : RegsPreserved smallRegs s u := fun i hi => (all i hi).trans (same i)
  refine ⟨u, ((Traced.steps prep).trans hash).trans (.steps step), ?_,
    (p.frame.trans rep.frame).trans (fun z _ => congrFun mem z), all⟩
  exact ⟨done, by rw [ok _ (by decide)]; exact h.even, ports', h.record, h.apart,
    (ok _ (by decide)).trans h.out, (ok _ (by decide)).trans h.initial, h.bound,
    (ok _ (by decide)).trans h.stop, (ok _ (by decide)).trans h.slot, h.degree,
    Nat.le_of_succ_le h.count, (keep _ (by decide)).trans ((rep.regs _).trans tag), cur⟩

#print axioms start
#print axioms onward

end

end Alias29.U2752.Signer.MenuChain
