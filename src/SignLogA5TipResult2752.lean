import SignLogA5MenuPair2752
import OwnerMenu2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.OwnerTip
variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}


theorem stepAt (hc : CodeAt im p code) (i : Nat) {inst : Instr}
    (pc : s.pc = atPC p i) (step : ordinaryStep s (.base inst) = some t)
    (dec : code[i]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 t := by
  cases e : code[i]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have op := (CodeAt.fetch_at hc i x e s pc).trans dec
    exact (Steps.step op step (.refl _)).of_eq rfl cost

theorem nextAt (hc : CodeAt im p code) (i : Nat) {inst : Instr}
    (pc : s.pc = atPC p i) (step : ordinaryStep s (.base inst) = some (t.setPC (s.pc+4)))
    (dec : code[i]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 (t.setPC (atPC p (i+1))) := by
  rw [← plus, ← pc]
  exact stepAt hc i pc step dec cost

private theorem test (hc : CodeAt im p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (ok : a+32*n+32 ≤ 2^24) :
    Steps im s 1 1 (s.setPC (if n = 0 then atPC p 21 else atPC p 11)) := by
  refine stepAt hc 10 (inst := .BEQ .x9 .x8 44) pc ?_ rfl rfl
  have eq : s.getReg .x9 = s.getReg .x8 ↔ n = 0 := by
    rw [ptr,stop,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [classify_sound (m := .branch .eq .x9 .x8 44) rfl, Micro.exec, CmpOp.eval,pc,plus,
    if_congr (beq_iff_eq.trans eq) rfl rfl]
  rw [show atPC p 10 + 44 = atPC p 21 by unfold atPC; rw [BitVec.add_assoc]; rfl]

private theorem loadWord (s : MachineState) {k : Nat} (off : BitVec 12)
    (ptr : s.getReg .x9 = w a) (delta : signExtend12 off = w k)
    (al : (a+k)%8 = 0) (ok : a+k+8 ≤ 2^24) :
    ordinaryStep s (.base (.LD .x18 .x9 off)) =
      some ((s.setReg .x18 (s.getMem (w (a+k)))).setPC (s.pc+4)) := by
  have valid : accessValid (w (a+k)) 8 = true := by
    apply accessValid_of_nat
    · unfold MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact al
  rw [classify_sound (m := .load .d .x18 .x9 (signExtend12 off)) rfl,
    Micro.exec,ptr,delta,bv_ofNat_add,LoadKind.width,if_pos valid]
  rfl

private theorem wordTest (hc : CodeAt im p code) {i k : Nat} {off : BitVec 12}
    {br : BitVec 13} {off64 v : Word} {r : Reg} (hr : r ≠ .x18) (pc : s.pc = atPC p i)
    (ptr : s.getReg .x9 = w a) (d1 : signExtend12 off = w k)
    (al : (a+k)%8 = 0) (ok : a+k+8 ≤ 2^24) (hv : s.getReg r = v)
    (hcl : classify (.base (.BNE .x18 r br)) = some (.branch .ne .x18 r off64))
    (d2 : atPC p (i+1) + off64 = atPC p 19)
    (dec1 : code[i]?.bind decodeInstruction = some (.base (.LD .x18 .x9 off)))
    (dec2 : code[i+1]?.bind decodeInstruction = some (.base (.BNE .x18 r br))) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (w (a+k)) = v then atPC p (i+2) else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have load := nextAt hc i pc (loadWord s off ptr d1 al ok) dec1 rfl
  let u := (s.setReg .x18 (s.getMem (w (a+k)))).setPC (atPC p (i+1))
  have ur : u.getReg r = v := by cases r <;> first | exact absurd rfl hr | exact hv
  have branch : Steps im u 1 1
      (u.setPC (if s.getMem (w (a+k)) = v then atPC p (i+2) else atPC p 19)) := by
    refine stepAt hc (i+1) (inst := .BNE .x18 r br) rfl ?_ dec2 rfl
    rw [classify_sound hcl, Micro.exec, CmpOp.eval, ur,
      show u.pc = atPC p (i+1) from rfl, plus, if_congr bne_iff_ne rfl rfl, ite_not, d2]
    rfl
  refine ⟨_,load.trans branch,rfl,?_,rfl⟩
  intro x hx; cases x <;> first | exact absurd (by decide) hx | rfl

private theorem lowTest (hc : CodeAt im p code) (pc : s.pc = atPC p 11)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (w a) = lo then atPC p 13 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem :=
  wordTest hc (i := 11) (k := 0) (off := 0) (br := 28) (by decide) pc ptr rfl al (by omega) l
    rfl (by unfold atPC; rw [BitVec.add_assoc]; rfl) rfl rfl

private theorem highTest (hc : CodeAt im p code) (pc : s.pc = atPC p 13)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (h : s.getReg .x16 = hi) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (w (a+8)) = hi then atPC p 15 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem :=
  wordTest hc (i := 13) (k := 8) (off := 8) (br := 20) (by decide) pc ptr rfl (by omega) (by omega) h
    rfl (by unfold atPC; rw [BitVec.add_assoc]; rfl) rfl rfl

private theorem probe (hc : CodeAt im p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*(n+1)))
    (al : a%8 = 0) (ok : a+32*(n+1)+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let k := probeCost s.mem a lo
    ∃ t, Steps im s k k t ∧ t.pc = (if Same s.mem a lo hi then atPC p 15 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have start := test hc pc ptr stop ok
  obtain ⟨t, low, jump, regs, mem⟩ :=
    lowTest hc (s := s.setPC (atPC p 11)) rfl ptr al (by omega) l
  change t.pc = (if s.mem (w a) = lo then atPC p 13 else atPC p 19) at jump
  change t.mem = s.mem at mem
  have kept : RegsPreserved [.x18] s t :=
    fun r hr => (regs r hr).trans MachineState.getReg_setPC
  dsimp only [probeCost, Same]
  by_cases eq : s.mem (w a) = lo
  · rw [if_pos eq] at jump ⊢
    obtain ⟨u, high, next, r, mem'⟩ :=
      highTest hc jump ((kept _ (by decide)).trans ptr) al (by omega)
        ((kept _ (by decide)).trans h)
    simp only [MachineState.getMem,mem] at next
    refine ⟨u,(start.trans low).trans high,?_,kept.trans r (fun _ h => h) (fun _ h => h),mem'.trans mem⟩
    simpa only [eq,true_and] using next
  · rw [if_neg eq] at jump ⊢
    exact ⟨t,start.trans low,jump.trans (if_neg (fun yes => eq yes.1)).symm,kept,mem⟩

private theorem hit (hc : CodeAt im p code) (pc : s.pc = atPC p 15)
    (old : s.getReg .x9 = w a) (dst : s.getReg .x8 = w b)
    (ha : Valid (a+28)) (hb : Valid (b+28)) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = atPC p 21 ∧ RegsPreserved [.x26] s t ∧
      t.getReg .x26 = 1 ∧ t.mem = (mark s b (some a)).mem := by
  have one := nextAt hc 15 (inst := .ADDI .x26 .x0 1)
    (t := s.setReg .x26 1) pc rfl rfl rfl
  let u := (s.setReg .x26 1).setPC (atPC p 16)
  have first := nextAt hc 16 (s := u) rfl (save u .x9 .x26 28 old (k := 28) rfl ha) rfl rfl
  let v := (store u (a+28) 1).setPC (atPC p 17)
  have last := nextAt hc 17 (s := v) rfl (save v .x8 .x26 28 dst (k := 28) rfl hb) rfl rfl
  let y := (store v (b+28) 1).setPC (atPC p 18)
  have jump : Steps im y 1 1 (y.setPC (atPC p 21)) := by
    refine stepAt hc 18 (inst := .JAL .x0 12) rfl ?_ rfl rfl
    change some (y.setPC (atPC p 18 + signExtend21 12)) = _
    unfold atPC; rw [BitVec.add_assoc]; rfl
  refine ⟨_,((one.trans first).trans last).trans jump,rfl,?_,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

private theorem skip (hc : CodeAt im p code) (pc : s.pc = atPC p 19)
    (ptr : s.getReg .x9 = w a) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = atPC p 10 ∧ RegsPreserved [.x9] s t ∧
      t.getReg .x9 = w (a+32) ∧ t.mem = s.mem := by
  have move := nextAt hc 19 (inst := .ADDI .x9 .x9 32)
    (t := s.setReg .x9 (w (a+32))) pc (by
      rw [classify_sound (m := .alu .x9 .add (.reg .x9) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x9 (w (a+32))).setPC (atPC p 20)
  have back : Steps im u 1 1 (u.setPC (atPC p 10)) := by
    refine stepAt hc 20 (inst := .JAL .x0 (-40)) rfl ?_ rfl rfl
    change some (u.setPC (atPC p 20 + signExtend21 (-40))) = _
    unfold atPC; rw [BitVec.add_assoc]; rfl
  refine ⟨_,move.trans back,rfl,?_,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

theorem scanAt (hc : CodeAt im p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let r := search s.mem lo hi a n
    ∃ t, Steps im s r.cost r.cost t ∧ t.pc = atPC p 21 ∧
      RegsPreserved [.x9,.x18,.x26] s t ∧ t.getReg .x26 = flag s r.found ∧
      t.mem = (mark s (a+32*n) r.found).mem := by
  induction n generalizing a s with
  | zero => exact ⟨_,test hc pc ptr stop ok,rfl,fun _ _ => MachineState.getReg_setPC,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u, ops, jump, keep, mem⟩ := probe hc pc ptr stop al ok l h
    have cur := (keep .x9 (by decide)).trans ptr
    have dst := (keep .x8 (by decide)).trans stop
    dsimp only
    rw [search]
    by_cases eq : Same s.mem a lo hi
    · rw [if_pos eq] at jump ⊢
      obtain ⟨t, run, done, regs, found, mark'⟩ := hit hc jump cur dst
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [probeCost, if_pos eq.1] at ops
      exact ⟨t,ops.trans run,done,keep.trans regs (by decide) (by decide),
        found,mark'.trans (mark_congr mem _ _)⟩
    · rw [if_neg eq] at jump ⊢
      obtain ⟨v, more, next, regs, cur', mem'⟩ := skip hc jump cur
      have r : RegsPreserved [.x9,.x18] s v := keep.trans regs (by decide) (by decide)
      have plus' : a+32+32*n = a+32*(n+1) := by omega
      have stop' : v.getReg .x8 = w (a+32+32*n) := by
        rw [plus']
        exact (r _ (by decide)).trans stop
      obtain ⟨t, run, done, regs', found, mark'⟩ := ih next cur' stop'
        (by omega) (by omega) ((r _ (by decide)).trans l) ((r _ (by decide)).trans h)
      have e := mem'.trans mem
      rw [e] at run found mark'
      rw [plus'] at mark'
      refine ⟨t,(ops.trans more).trans run,done,
        r.trans regs' (by decide) (fun _ hr => hr),?_,mark'.trans (mark_congr e _ _)⟩
      rw [found]
      dsimp only
      cases (search s.mem lo hi (a+32) n).found with
      | none => exact r .x26 (by decide)
      | some _ => rfl
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.OwnerTip
variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}


private theorem init (hc : CodeAt im p code) (pc : s.pc = atPC p 7)
    (ptr : s.getReg .x8 = w b) (al : b%8 = 0) (ok : b+32 ≤ 2^24) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = atPC p 10 ∧
      RegsPreserved [.x18] s t ∧ t.mem = (label s b).mem := by
  have mask := nextAt hc 7 (inst := .ANDI .x18 .x15 255)
    (t := s.setReg .x18 (s.getReg .x15 &&& 255#64)) pc rfl rfl rfl
  let u := (s.setReg .x18 (s.getReg .x15 &&& 255#64)).setPC (atPC p 8)
  have tag := nextAt hc 8 (s := u) rfl
    (save u .x8 .x18 24 ptr (k := 24) rfl ⟨by omega,by omega⟩) rfl rfl
  let v := (store u (b+24) (byte s)).setPC (atPC p 9)
  have clear := nextAt hc 9 (s := v) rfl
    (save v .x8 .x0 28 ptr (k := 28) rfl ⟨by omega,by omega⟩) rfl rfl
  refine ⟨_,(mask.trans tag).trans clear,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

private theorem advance (hc : CodeAt im p code) (pc : s.pc = atPC p 21)
    (ptr : s.getReg .x8 = w b) (frame : s.getReg .x4 = w f)
    (ok : Valid (f+4)) (room : b+32 ≤ 2^24) :
    ∃ t, Steps im s (exitCost s) (exitCost s) t ∧ t.pc = dispatch s p ∧
      RegsPreserved [.x8] s t ∧ t.getReg .x8 = w (b+32) ∧
      t.mem = (store s (f+4) (b+32)).mem := by
  have move := nextAt hc 21 (inst := .ADDI .x8 .x8 32)
    (t := s.setReg .x8 (w (b+32))) pc (by
      rw [classify_sound (m := .alu .x8 .add (.reg .x8) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x8 (w (b+32))).setPC (atPC p 22)
  have put := nextAt hc 22 (s := u) rfl (save u .x4 .x8 4 frame (k := 4) rfl ok) rfl rfl
  rw [show u.getReg .x8 = w (b+32) from rfl,small room] at put
  let v := (store u (f+4) (b+32)).setPC (atPC p 23)
  have branch : Steps im v 1 1 (v.setPC (if s.getReg .x7 = 0 then resumePC p else atPC p 24)) := by
    refine stepAt hc 23 (inst := .BEQ .x7 .x0 (-280)) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .eq .x7 .x0 (-280)) rfl, Micro.exec,CmpOp.eval,
      show v.pc = atPC p 23 from rfl, plus, if_congr beq_iff_eq rfl rfl,
      show atPC p 23 + (-280) = resumePC p by
        unfold atPC resumePC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl]
    rfl
  have kept : RegsPreserved [.x8] s v := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  unfold exitCost dispatch
  split
  · next h =>
    rw [if_pos h] at branch
    exact ⟨_, (move.trans put).trans branch,rfl,fun r hr => kept r hr,rfl,rfl⟩
  · next h =>
    rw [if_neg h] at branch
    let y := v.setPC (atPC p 24)
    have jump : Steps im y 1 1 (y.setPC (seekPC p)) := by
      refine stepAt hc 24 (inst := .JAL .x0 (-356)) rfl ?_ rfl rfl
      change some (y.setPC (atPC p 24 + signExtend21 (-356))) = _
      unfold atPC seekPC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
    exact ⟨_, ((move.trans put).trans branch).trans jump,rfl,fun r hr => kept r hr,rfl,rfl⟩

private theorem store_congr (e : t.mem = s.mem) (a v : Nat) :
    (store t a v).mem = (store s a v).mem := by
  simp only [store, MachineState.setWord32,MachineState.setMem,MachineState.getMem,e]

private theorem older (s : MachineState) (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (z : Word) (hz : z.toNat < a+32*n) :
    (label s (a+32*n)).mem z = s.mem z := by
  unfold label
  exact (mem_other _ _ ⟨by omega,by omega⟩ z (by omega)).trans
    (mem_other _ _ ⟨by omega,by omega⟩ z (by omega))



theorem finishAt (hc : CodeAt im p code) (r : Returned s p f a n) :
    ∃ t, Steps im s (cost s a n) (cost s a n) t ∧ Done s t p f a n := by
  have al := r.records
  have sep := r.apart
  have room := r.room
  have fa := r.align
  obtain ⟨u, first, begin', keep, mem⟩ := init hc r.pc r.dst (by omega) room
  have scanAt' := scanAt hc begin' ((keep _ (by decide)).trans r.start)
    ((keep _ (by decide)).trans r.dst) al room (keep _ (by decide)) (keep _ (by decide))
  have same : search u.mem (s.getReg .x15) (s.getReg .x16) a n = lookup s a n := by
    rw [mem]
    exact search_congr (fun z _ hz => older s al room z hz) (by omega)
  dsimp only at scanAt'
  rw [same] at scanAt'
  obtain ⟨v, middle, end', regs, twins, mem'⟩ := scanAt'
  have both : RegsPreserved [.x9,.x18,.x26] s v :=
    keep.trans regs (by decide) (fun _ h => h)
  obtain ⟨t, last, done, rest, dst, result⟩ :=
    advance hc end' ((both _ (by decide)).trans r.dst) ((both _ (by decide)).trans r.frame)
      ⟨by omega,by omega⟩ room
  have branch := both .x7 (by decide)
  unfold exitCost at last
  unfold dispatch at done
  rw [branch] at last done
  refine ⟨t,(first.trans middle).trans last,done,both.trans rest (by decide) (by decide),
    dst,?_,result.trans (store_congr (mem'.trans (mark_congr mem _ _)) _ _)⟩
  rw [rest _ (by decide), twins]
  cases (lookup s a n).found with
  | none => exact keep .x26 (by decide)
  | some _ => rfl
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.OwnerTip
variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open Alias29.U2752.Signer.OwnerMenu
open Uniform2752.Digest (Place)
variable {q : Hash}


theorem installed (e : Entry s p f a n) (b : Back q s u v p f a n)
    (d : Alias29.U2752.Signer.OwnerTip.Done v t p f a n) : Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n := by
  have lo := e.frame_lo
  have hi := e.room
  have al := e.align
  have apart := e.apart
  have start := e.list_lo
  have found := b.lookup_eq e
  have base : (args s f a n).dest.toNat = a+32*n := small (by omega)
  have keep (z : Word) (sep : z.toNat ≠ f) (tag : z.toNat ≠ a+32*n+24)
      (old : ∀ i, (plan q s u f a n).found = some i → z.toNat ≠ i+24) :
      t.getMem z = v.getMem z := by
    apply d.frame b.toReturned z
    · rintro rfl; rw [small (by omega)] at sep; contradiction
    · rintro rfl; rw [small (by omega)] at tag; contradiction
    · intro i eq h
      rw [found] at eq
      have range := (search_found eq).2.1
      apply old i eq
      rw [h,small (by omega)]
  have root (z : Word) (hz : a+32*n ≤ z.toNat ∧ z.toNat < a+32*n+24) :
      t.getMem z = v.getMem z := by
    apply keep z (by omega) (by omega)
    intro i eq
    have range := (search_found eq).2.1
    omega
  have link {i : Nat} (h : i < 2) : t.getWord32 ((args s f a n).link i) =
      v.getWord32 ((args s f a n).link i) := by
    rw [getWord32_eq,getWord32_eq,root]
    rw [alignToDword_toNat,e.valid.link_nat h]
    omega
  have cur : read v f = a := by
    refine Eq.trans ?_ e.first
    rw [Alias29.U2752.Signer.OwnerTip.read,Alias29.U2752.Signer.OwnerTip.read,getWord32_eq,getWord32_eq,b.mem]
    · exact e.outside _ (by rw [alignToDword_toNat,small (by omega)]; omega)
    · rw [alignToDword_toNat,small (by omega)]; omega
  obtain ⟨tag,twin⟩ := d.new b.toReturned
  rw [byte,b.root.x15] at tag
  rw [found] at twin
  have saved : Saved s t := by
    intro r hr
    refine Eq.trans (d.keep r ?_) (b.saved r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨?_,⟨(d.keep _ (by decide)).trans b.ports.state,(d.keep _ (by decide)).trans b.ports.mode,
    (d.keep _ (by decide)).trans b.ports.src,(d.keep _ (by decide)).trans b.ports.len,
    (d.keep _ (by decide)).trans b.ports.dst⟩,saved,(d.keep _ (by decide)).trans b.link,d.dst,
    (d.keep _ (by decide)).trans b.divisor,
    ?_,⟨?_,?_,(d.keep _ (by decide)).trans b.root.x15,(d.keep _ (by decide)).trans b.root.x16⟩,
    (link (i := 0) (by decide)).trans b.left,(link (i := 1) (by decide)).trans b.right,?_,?_,
    d.last b.toReturned,tag,twin,?_,?_⟩
  · rw [d.pc,dispatch,dispatch,b.saved .x7 (by decide)]
  · rw [d.twins,found]
    cases (plan q s u f a n).found with
    | none => exact b.twins
    | some _ => rfl
  · exact (root (args s f a n).dest (by omega)).trans b.root.first
  · refine (root ((args s f a n).dest+8) ?_).trans b.root.second
    rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl]
    omega
  · have h : (0x2008 : Word).toNat = 0x2008 := rfl
    refine (keep 0x2008 (by omega) (by omega) ?_).trans b.position
    intro i eq
    have range := (search_found eq).1
    omega
  · refine (d.words (k := f) b.toReturned ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) ?_).trans cur
    intro i eq
    have range := (search_found eq).1
    omega
  · intro i eq
    rw [← found] at eq
    exact (d.matched b.toReturned eq).1
  · intro z out sep away old
    exact (keep z sep (by omega) old).trans (b.mem z out (by omega))

theorem placed (site : Alias29.U2752.Signer.OwnerMenu.Site p) : CodeAt image p Alias29.U2752.Signer.OwnerTip.code := by
  rcases site with rfl|rfl|rfl <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem resume {d : Place} (e : Entry s p f a n) (back : Back q s u v p f a n)
    (pass : s.getReg .x7 = 0) :
    ∃ t, good q Issue.ownerStop (.leaf d) v t (cost v a n) ∧ Alias29.U2752.Signer.OwnerTip.Done v t p f a n ∧
      Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n ∧ t.pc = resumePC p := by
  obtain ⟨t,run,done⟩ := finishAt (placed e.site) back.toReturned
  have out := installed e back done
  have pc : t.pc = resumePC p := by rw [out.pc,dispatch,if_pos pass]
  have stop : ¬ Direct.inside Issue.OwnerExit.windows t.pc := by
    rw [pc]
    rcases e.site with rfl|rfl|rfl <;> decide
  exact ⟨t,(Sides.quiet q d run stop).goodPath,done,out,pc⟩
end

#print axioms resume
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
