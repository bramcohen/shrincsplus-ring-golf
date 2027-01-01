import OwnerMatched2752
import SignLogHeadAppendExact2752
import Uniform2752TracePrefix

/-! At each of six sites a matched root goes directly to offer. A nonroot
issues one request and writes the pair before calling the capped helper. -/
namespace Alias29.U2752.SignerLog.PairStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site origin at_entry shift request Receipt)
open TopHash (PairReady pairState pairResult)
open HT3.Matched (Table Fresh)
open SignLoop.Counter (TPrefix)
open LogHeads
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

def callWord (b : Word) : BitVec 32 :=
  if b = 0x7798 then 0xaacfc0ef else if b = 0x7f7c then 0xac9fb0ef else
  if b = 0x87e0 then 0xa64fb0ef else if b = 0x3954 then 0x0cc000ef else
  if b = 0x4428 then 0xdb8ff0ef else 0xab5fe0ef

/-- Of the 60 words, only the load at offset 42 changes. -/
theorem block (h : Site b i) :
    CodeAt image (loc b i) ((OwnerMatched.code i).set 42 (callWord b)) := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem window (h : Site b i) :
    CodeAt image (origin b i + 136) ((OwnerMatched.code i).take 42) := by
  have p := CodeAt.sub (block h) 0 42 (by change _ ≤ 60; decide)
  rw [at_entry]
  rw [show loc b i + BitVec.ofNat 64 (4*0) = loc b i from BitVec.add_zero _] at p
  exact p

private theorem branch (h : Site b i) (pc : s.pc = loc b i) :
    fetch image s = some (.base (.BEQ .x4 .x6 576)) :=
  (CodeAt.fetch_at (block h) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl

theorem twins (h : Site b i) : TopTwins.ScanAt image (loc b (i+43)) := by
  have a := CodeAt.sub (block h) 43 11 (by change _ ≤ 60; decide)
  rw [shift] at a
  exact a

/-- A root dispatch jumps directly to offer, without a HASH or stores. -/
theorem root (h : Site b i) (pc : s.pc = loc b i) (eq : s.getReg .x4 = s.getReg .x6) :
    Steps image s 1 1 (s.setPC (loc b (i+144))) := by
  refine .step (branch h pc) ?_ (.refl _)
  rw [classify_sound (m := .branch .eq .x4 .x6 576) rfl, Micro.exec,CmpOp.eval,eq,
    if_pos (by simp),pc,← shift]
  rfl

private theorem same_end {k c d : Nat} (p : Steps Signer.image s k c t)
    (q : Steps Signer.image s k d u) : t = u := by
  induction p generalizing d u with
  | refl => cases q; rfl
  | @step s v t op k c f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

private theorem prep (site : Site b i) (pc : s.pc = loc b i) (h : PairReady s) :
    Steps image s 13 13 (pairState s (origin b i)) ∧
      Issued.QueryAt image (request s) (pairState s (origin b i)) := by
  let base := origin b i
  have here := window site
  have start : s.pc = base + 136 := pc.trans at_entry.symm
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 576)) = some (s.setPC (base+140)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,start,
      BitVec.add_assoc,beq_false_of_ne h.nonroot,Bool.false_eq_true,if_false]
    rfl
  have code := CodeAt.sub here 1 12 (by change _ ≤ 42; decide)
  rw [BitVec.add_assoc] at code
  have run := symRun_reloc TopHash.pair rfl code (s.setPC (base+140))
    rfl ((Oblig.all_setPC s _ _).mpr h.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [TopHash.pair.res,E.eval]),SymState.toState_setPC_base] at run
  have call := h.call_shared site.pair start
  refine ⟨.step (branch site pc) step run,?_,call.ports.mode,call.valid,call.input⟩
  refine (CodeAt.fetch_at here 13 0x73 rfl _ ?_).trans decode_ecall
  rw [BitVec.add_assoc]
  rfl

private theorem parse (site : Site b i) (h : PairReady s) (a : BitVec 256) :
    Steps image (writeHash (pairState s (origin b i)) a) 11 14
      (pairResult s (origin b i) a) := by
  let base := origin b i
  let t := writeHash (pairState s base) a
  let u := TopHash.pairTail.res.st.toState t (base+196)
  have here := window site
  have code := CodeAt.sub here 14 1 (by change _ ≤ 42; decide)
  have reduce := CodeAt.sub here 15 10 (by change _ ≤ 42; decide)
  rw [BitVec.add_assoc] at code reduce
  have start : t.pc = base + 192 := by
    change base + 188 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have step := symRun_reloc TopHash.pairTail rfl code t start True.intro
  rw [bv_reloc_off _ _ _ 196 (by simp [TopHash.pairTail.res,E.eval])] at step
  have dst : u.getReg .x12 = 0x2040 := h.dst
  have valid : TopHash.reduce.res.obligs u := by
    simp only [Result.obligs,TopHash.reduce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have run := symRun_reloc TopHash.reduce rfl reduce u rfl valid
  rw [bv_reloc_off _ _ _ 236 (by simp [TopHash.reduce.res,E.eval])] at run
  exact step.trans run

private def writes := (TopHash.code.drop 59).take 17
shrincs_block headRun := symRun {noAlias := true} writes 4096 17

private def pending (s : MachineState) (b : Word) (i : Nat) :=
  headRun.res.st.toState s (loc b (i+42))

private theorem write {im : Image} (code : CodeAt im (origin b i + 236) writes)
    (space : TopHash.Space s) (pc : s.pc = origin b i + 236) :
    Steps im s 17 32 (pending s b i) := by
  have valid : headRun.res.obligs s := space.valid.2.2.2.2.2
  have run := symRun_reloc headRun rfl code s pc valid
  rw [bv_reloc_off _ _ _ 304 (by simp [headRun.res,E.eval])] at run
  have pos : origin b i + 304 = loc b (i+42) := by
    rw [← shift 42,← at_entry,BitVec.add_assoc]
    rfl
  rw [pos] at run
  exact run

def entering (b : Word) (i : Nat) (w : MachineState) :=
  (w.setReg .x1 (loc b (i+43))).setPC 0x3c54

private theorem jump (site : Site b i) (pc : s.pc = loc b (i+42)) :
    Steps image s 1 1 (entering b i s) := by
  refine Append.one (m := .jal .x1 (0x3c54 - loc b (i+42)))
    (CodeAt.fetch_at (block site) 42 (callWord b) rfl s (pc.trans (shift 42).symm)) ?_ ?_ ?_
  · cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl
  · cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl
  · rw [Micro.exec,pc]
    cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl

/-- View of the committed record with the START cursor loaded. Only x16
and the pc differ from the state immediately before the helper call. -/
def cursor (b : Word) (i : Nat) (w : MachineState) :=
  (w.setReg .x16 (Append.pointer w (w.getReg .x4))).setPC (loc b (i+43))

private theorem load (site : Site b i) (pc : s.pc = loc b (i+42))
    (valid : accessValid (s.getReg .x4) 4 = true) :
    Steps Signer.image s 1 1 (cursor b i s) := by
  refine Append.one (m := .load .wu .x16 .x4 0#64)
    (CodeAt.fetch_at site.image 42 0x00026803 rfl s (pc.trans (shift 42).symm)) rfl rfl ?_
  rw [Micro.exec,BitVec.add_zero,LoadKind.width,if_pos valid,pc]
  cases site with
  | owner h => cases h <;> rfl
  | lower h => cases h <;> rfl

/-- The HASH answer and packet persist in the actual helper state. The
prior cursor view uses precisely the same stored bytes, including both
child links, as the state reached after the JAL. -/
structure Committed (b : Word) (i : Nat) (s w : MachineState) (a : BitVec 256)
    (n m : Nat) : Prop where
  pc : w.pc = loc b (i+42)
  fresh : Fresh s (cursor b i w) a n m
  receipt : Receipt s (entering b i w) a
  label : (entering b i w).getReg .x16 =
    TopHash.residue (TopHash.modulus s) (a.extractLsb' 0 64) (TopHash.mid a)

theorem reply (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (table : Table s n m) (a : BitVec 256) :
    ∃ w, Steps image (writeHash (pairState s (origin b i)) a) 29 47 (entering b i w) ∧
      Committed b i s w a n m := by
  let y := pairResult s (origin b i) a
  let w := pending y b i
  obtain ⟨p,next,data⟩ := pair.reply_shared site.pair (pc.trans at_entry.symm) a
  obtain ⟨space,_,modEq⟩ := table.space.move data.toFrame
  have old := CodeAt.sub site.pair.store 0 17 (by decide)
  rw [show origin b i + 236 + BitVec.ofNat 64 (4*0) = origin b i + 236 from BitVec.add_zero _] at old
  have current := CodeAt.sub (window site) 25 17 (by change _ ≤ 42; decide)
  rw [BitVec.add_assoc] at current
  have x4 : w.getReg .x4 = y.getReg .x4 := rfl
  have valid : accessValid (w.getReg .x4) 4 = true := by
    rw [x4,← BitVec.add_zero (y.getReg .x4)]
    exact space.nodeFrame.valid 0 4 (by decide) (by decide) (by decide)
  obtain ⟨t,back,_,fresh,receipt⟩ := OwnerMatched.reply site pc pair table a
  have eq : t = cursor b i w :=
    same_end back ((p.trans (write old space next)).trans (load site rfl valid))
  rw [eq] at fresh receipt
  have head : Steps image y 17 32 w := write current space next
  refine ⟨w,((parse site pair a).trans head).trans (jump site rfl),rfl,fresh,?_,?_⟩
  · exact ⟨⟨⟨receipt.mode,receipt.src,receipt.bytes,receipt.dst,receipt.radix⟩,
      receipt.words⟩,receipt.request,receipt.tree⟩
  · change w.getReg .x16 = _
    rw [← modEq]
    have low : y.getReg .x13 = _ := data.x13
    have mid : y.getReg .x14 = _ := data.x14
    simp only [w,pending,SymState.toState_getReg,headRun.res,RegFile.get,E.eval,
      UnOp.eval,BinOp.eval,low,mid]
    rfl

structure Path (b : Word) (i : Nat) (h : Hash) (s t : MachineState) : Prop where
  prep : Steps image s 13 13 (pairState s (origin b i))
  op : Issued.QueryAt image (request s) (pairState s (origin b i))
  tail : Steps image (writeHash (pairState s (origin b i)) (h (request s))) 29 47 t

theorem Path.prefix {h : Hash} (run : Path b i h s t) :
    TPrefix image h (Eq t) s [request s] 1 60 :=
  .steps run.prep (.hash run.op (.steps run.tail (.next rfl)))

theorem run (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (table : Table s n m) (h : Hash) :
    ∃ w, Path b i h s (entering b i w) ∧ Committed b i s w (h (request s)) n m := by
  obtain ⟨start,op⟩ := prep site pc pair
  obtain ⟨w,post,out⟩ := reply site pc pair table (h (request s))
  exact ⟨w,⟨start,op,post⟩,out⟩

variable {w : MachineState} {a : BitVec 256}

theorem Committed.record (out : Committed b i s w a n m) :
    HT3.Matched.Record s (entering b i w) a m := by
  obtain ⟨_,_,pos,e⟩ := out.fresh.saved
  constructor <;> rw [← pos]
  exacts [e.lo,e.hi,e.left,e.right,e.label]

private theorem Committed.frame (out : Committed b i s w a n m) (table : Table s n m) :
    TopHash.Span ((entering b i w).getReg .x4) 64 ∧
    (entering b i w).getReg .x6 = s.getReg .x6 ∧
    Append.parent (entering b i w) = TopHash.parent s := by
  have x4 : (entering b i w).getReg .x4 = s.getReg .x4 := out.fresh.frame
  obtain ⟨v,data,pos,e⟩ := out.fresh.saved
  refine ⟨x4.symm ▸ table.space.nodeFrame, (e.kept .x6 (by decide)).trans
    (data.regs .x6 (by decide)),?_⟩
  have lo := table.space.nodeFrame.lo
  have hi := table.space.nodeFrame.hi
  have al := table.space.nodeFrame.align
  have dest := table.space.nodeBefore
  have small : MEMORY_BYTES < 2^64 := by decide
  have off : (s.getReg .x4 + 20).toNat = (s.getReg .x4).toNat + 20 :=
    BitVec.toNat_add_of_lt (by change _ + 20 < _; omega)
  have addr : (s.getReg .x4 + 16).toNat = (s.getReg .x4).toNat + 16 :=
    BitVec.toNat_add_of_lt (by change _ + 16 < _; omega)
  have align : alignToDword (s.getReg .x4 + 20) = s.getReg .x4 + 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,off,addr]
    omega
  have upper : byteOffset (s.getReg .x4 + 20) / 4 = 1 := by
    unfold byteOffset
    rw [BitVec.toNat_and,off]
    change ((s.getReg .x4).toNat + 20 &&& (2^3-1)) / 4 = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have mem : (entering b i w).getMem (s.getReg .x4 + 16) = s.getMem (s.getReg .x4 + 16) :=
    (e.mem _ (.inl (by rw [pos]; omega))).trans (data.mem _ (.inr (by omega)))
  unfold Append.parent Append.pointer TopHash.parent
  rw [x4,MachineState.getWord32,align,upper,mem]

variable {h : Hash}

theorem Path.extend {k : Nat} (path : Path b i h s t) (steps : Steps image t k k u) :
    TPrefix image h (Eq u) s [request s] 1 (60+k) := by
  rw [show 60+k = 13+(47+(k+0)) by omega]
  exact .steps path.prep (.hash path.op (.steps path.tail (.steps steps (.next rfl))))

/-- Below depth one, the helper returns to the first twin test. The
cursor view and the actual state agree except for the link and parent. -/
theorem Committed.deep (out : Committed b i s w (h (request s)) n m)
    (site : Site b i) (table : Table s n m) (path : Path b i h s (entering b i w))
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    ∃ t, Steps image (entering b i w) 4 4 t ∧ TPrefix image h (Eq t) s [request s] 1 64 ∧
      t.pc = loc b (i+43) ∧ t.getReg .x1 = loc b (i+43) ∧ t.getReg .x9 = TopHash.parent s ∧
      t.mem = (cursor b i w).mem ∧
      (∀ r, r ≠ .x1 → r ≠ .x9 → t.getReg r = (cursor b i w).getReg r) ∧
      TopTwins.Layout t n ∧ Receipt s t (h (request s)) := by
  obtain ⟨frame,x6,parent⟩ := out.frame table
  have steps := Append.deeper (s := entering b i w) Append.entrySite rfl
    (frame.valid 20 4 (by decide) (by decide) (by decide))
    (by rw [← BitVec.add_zero ((entering b i w).getReg .x4)]
        exact frame.valid 0 4 (by decide) (by decide) (by decide))
    (by rw [parent,x6]; exact deep)
  refine ⟨_,steps,path.extend steps,?_,rfl,parent,rfl,?_,?_,?_⟩
  · change loc b (i+43) &&& ~~~1#64 = _
    cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl
  · intro r h1 h9
    cases r <;> first | rfl | contradiction
  · have l := out.fresh.layout
    exact ⟨⟨l.aligned,l.entries,l.room⟩,l.frameAligned,l.before⟩
  · have r := out.receipt
    exact ⟨⟨⟨r.mode,r.src,r.bytes,r.dst,r.radix⟩,r.words⟩,r.request,r.tree⟩

/-- At depth one the indexed append bypasses the twin test. Its address
chain is an additional input at the call, after the pair writes. -/
theorem Committed.indexed {xs : List Word} {d : Word}
    (out : Committed b i s w (h (request s)) n m)
    (site : Site b i) (table : Table s n m) (path : Path b i h s (entering b i w))
    (near : TopHash.parent s = s.getReg .x6)
    (chain : Append.Chain (entering b i w) (Append.bucket (entering b i w)) xs d) :
    let v := Append.loaded (entering b i w)
    ∃ t k, Steps image (entering b i w) k k t ∧ TPrefix image h (Eq t) s [request s] 1 (60+k) ∧
      k ≤ 2567 ∧ Append.Outcome v t d xs 256 ∧
      (Append.Accept v xs 256 → k ≤ 10 * xs.length + 10 ∧ t.pc = loc b (i+54)) ∧
      (¬Append.Accept v xs 256 → t.pc = loc b (i+199)) := by
  obtain ⟨frame,x6,parent⟩ := out.frame table
  obtain ⟨t,k,steps,limit,cost,result⟩ :=
    Append.indexed_exact Append.entrySite appendSite rfl
      (frame.valid 20 4 (by decide) (by decide) (by decide))
      (frame.valid 8 4 (by decide) (by decide) (by decide))
      (by rw [parent,x6]; exact near) chain
  refine ⟨t,k,steps,path.extend steps,limit,result,fun ok => ⟨cost ok,?_⟩,fun bad => ?_⟩
  · refine (result.saved ok).1.trans ?_
    change (loc b (i+43) + 44) &&& ~~~1#64 = _
    cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl
  · refine (result.miss bad).1.trans ?_
    change (loc b (i+43) + 624) &&& ~~~1#64 = _
    cases site with
    | owner h => cases h <;> rfl
    | lower h => cases h <;> rfl

#print axioms root
#print axioms twins
#print axioms run
#print axioms Path.prefix
#print axioms Committed.record
#print axioms Committed.deep
#print axioms Committed.indexed
end Alias29.U2752.SignerLog.PairStore
