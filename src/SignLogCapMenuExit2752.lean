import SignLogCapWalkWindow2752
import SignLogCapMenuStub2752

namespace Alias29.U2752.Signer.OwnerTip.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
variable {s t : MachineState} {p lo hi : Word} {a b n : Nat}

private theorem test (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (ok : a+32*n+32 ≤ 2^24) :
    Steps image s 1 1 (s.setPC (if n = 0 then atPC p 21 else atPC p 11)) := by
  refine single hc 10 (inst := .BEQ .x9 .x8 44) pc ?_ rfl rfl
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

private theorem lowTest (hc : CodeAt image p code) (pc : s.pc = atPC p 11)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if s.getMem (w a) = lo then atPC p 13 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have load := nextPC hc 11 pc
    (loadWord s (k := 0) 0 ptr rfl al (by omega)) rfl rfl
  let u := (s.setReg .x18 (s.getMem (w a))).setPC (atPC p 12)
  have branch : Steps image u 1 1
      (u.setPC (if s.getMem (w a) = lo then atPC p 13 else atPC p 19)) := by
    refine single hc 12 (inst := .BNE .x18 .x15 28) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x18 .x15 28) rfl, Micro.exec, CmpOp.eval,
      show u.getReg .x15 = lo from l, show u.pc = atPC p 12 from rfl, plus,
      if_congr bne_iff_ne rfl rfl, ite_not,
      show atPC p 12 + 28 = atPC p 19 by unfold atPC; rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨_,load.trans branch,rfl,?_,rfl⟩
  intro i h
  cases i <;> first | exact absurd (by decide) h | rfl

private theorem highTest (hc : CodeAt image p code) (pc : s.pc = atPC p 13)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (h : s.getReg .x16 = hi) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if s.getMem (w (a+8)) = hi then atPC p 15 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have load := nextPC hc 13 pc
    (loadWord s (k := 8) 8 ptr rfl (by omega) (by omega)) rfl rfl
  let u := (s.setReg .x18 (s.getMem (w (a+8)))).setPC (atPC p 14)
  have branch : Steps image u 1 1
      (u.setPC (if s.getMem (w (a+8)) = hi then atPC p 15 else atPC p 19)) := by
    refine single hc 14 (inst := .BNE .x18 .x16 20) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x18 .x16 20) rfl, Micro.exec, CmpOp.eval,
      show u.getReg .x16 = hi from h, show u.pc = atPC p 14 from rfl, plus,
      if_congr bne_iff_ne rfl rfl, ite_not,
      show atPC p 14 + 20 = atPC p 19 by unfold atPC; rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨_,load.trans branch,rfl,?_,rfl⟩
  intro i hr
  cases i <;> first | exact absurd (by decide) hr | rfl




structure UnitRun (q : Hash) (s t : MachineState) (n : Nat) : Prop where
  prefixRun : Prefix SignerLog.image q ownerStop s t n
  steps : Steps SignerLog.image s n n t

theorem UnitRun.trans {q : Hash} {u : MachineState} {j : Nat}
    (x : UnitRun q s t n) (y : UnitRun q t u j) : UnitRun q s u (n+j) :=
  ⟨x.prefixRun.trans y.prefixRun,x.steps.trans y.steps⟩

open SignerLog.Scan.TargetStages.Issue.Menu (Checked)

private theorem blockOf {k c : Nat} (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p k)
    (run : Steps image s c c t) (cut : Prefix SignerLog.image q ownerStop s t c)
    (ok : Checked (atPC p k).toNat c) : UnitRun q s t c :=
  ⟨cut, ok.transfer run (by rw [pc]) (by rw [pc])⟩

theorem block7 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 7)
    (run : Steps image s 3 3 t) : UnitRun q s t 3 :=
  blockOf site q pc run (site.cut7 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block10 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 10)
    (run : Steps image s 1 1 t) : UnitRun q s t 1 :=
  blockOf site q pc run (site.cut10 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block11 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 11)
    (run : Steps image s 2 2 t) : UnitRun q s t 2 :=
  blockOf site q pc run (site.cut11 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block13 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 13)
    (run : Steps image s 2 2 t) : UnitRun q s t 2 :=
  blockOf site q pc run (site.cut13 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block15 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 15)
    (run : Steps image s 4 4 t) : UnitRun q s t 4 :=
  blockOf site q pc run (site.cut15 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block19 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 19)
    (run : Steps image s 2 2 t) : UnitRun q s t 2 :=
  blockOf site q pc run (site.cut19 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block21 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 21)
    (run : Steps image s 3 3 t) : UnitRun q s t 3 :=
  blockOf site q pc run (site.cut21 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

theorem block24 (site : OwnerMenu.Site p) (q : Hash) (pc : s.pc = atPC p 24)
    (run : Steps image s 1 1 t) : UnitRun q s t 1 :=
  blockOf site q pc run (site.cut24 q pc run) (by rcases site with rfl | rfl | rfl <;> unfold Checked <;> decide +kernel)

private theorem probe (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*(n+1)))
    (al : a%8 = 0) (ok : a+32*(n+1)+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let k := probeCost s.mem a lo
    ∃ t, UnitRun q s t k ∧ t.pc = (if Same s.mem a lo hi then atPC p 15 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have start := test hc pc ptr stop ok
  obtain ⟨t, low, jump, regs, mem⟩ :=
    lowTest hc (s := s.setPC (atPC p 11)) rfl ptr al (by omega) l
  change t.pc = (if s.mem (w a) = lo then atPC p 13 else atPC p 19) at jump
  change t.mem = s.mem at mem
  have kept : RegsPreserved [.x18] s t :=
    fun r hr => (regs r hr).trans MachineState.getReg_setPC
  have base := (block10 site q pc start).trans
    (block11 site q (s := s.setPC (atPC p 11)) rfl low)
  dsimp only [probeCost, Same]
  by_cases eq : s.mem (w a) = lo
  · rw [if_pos eq] at jump ⊢
    obtain ⟨u, high, next, r, mem'⟩ :=
      highTest hc jump ((kept _ (by decide)).trans ptr) al (by omega)
        ((kept _ (by decide)).trans h)
    simp only [MachineState.getMem,mem] at next
    refine ⟨u,base.trans (block13 site q jump high),?_,kept.trans r (fun _ h => h) (fun _ h => h),mem'.trans mem⟩
    simpa only [eq,true_and] using next
  · rw [if_neg eq] at jump ⊢
    exact ⟨t,base,jump.trans (if_neg (fun yes => eq yes.1)).symm,kept,mem⟩

private theorem hit (hc : CodeAt image p code) (pc : s.pc = atPC p 15)
    (old : s.getReg .x9 = w a) (dst : s.getReg .x8 = w b)
    (ha : Valid (a+28)) (hb : Valid (b+28)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = atPC p 21 ∧ RegsPreserved [.x26] s t ∧
      t.getReg .x26 = 1 ∧ t.mem = (mark s b (some a)).mem := by
  have one := nextPC hc 15 (inst := .ADDI .x26 .x0 1)
    (t := s.setReg .x26 1) pc rfl rfl rfl
  let u := (s.setReg .x26 1).setPC (atPC p 16)
  have first := nextPC hc 16 (s := u) rfl (save u .x9 .x26 28 old (k := 28) rfl ha) rfl rfl
  let v := (store u (a+28) 1).setPC (atPC p 17)
  have last := nextPC hc 17 (s := v) rfl (save v .x8 .x26 28 dst (k := 28) rfl hb) rfl rfl
  let y := (store v (b+28) 1).setPC (atPC p 18)
  have jump : Steps image y 1 1 (y.setPC (atPC p 21)) := by
    refine single hc 18 (inst := .JAL .x0 12) rfl ?_ rfl rfl
    change some (y.setPC (atPC p 18 + signExtend21 12)) = _
    unfold atPC; rw [BitVec.add_assoc]; rfl
  refine ⟨_,((one.trans first).trans last).trans jump,rfl,?_,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

private theorem skip (hc : CodeAt image p code) (pc : s.pc = atPC p 19)
    (ptr : s.getReg .x9 = w a) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = atPC p 10 ∧ RegsPreserved [.x9] s t ∧
      t.getReg .x9 = w (a+32) ∧ t.mem = s.mem := by
  have move := nextPC hc 19 (inst := .ADDI .x9 .x9 32)
    (t := s.setReg .x9 (w (a+32))) pc (by
      rw [classify_sound (m := .alu .x9 .add (.reg .x9) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x9 (w (a+32))).setPC (atPC p 20)
  have back : Steps image u 1 1 (u.setPC (atPC p 10)) := by
    refine single hc 20 (inst := .JAL .x0 (-40)) rfl ?_ rfl rfl
    change some (u.setPC (atPC p 20 + signExtend21 (-40))) = _
    unfold atPC; rw [BitVec.add_assoc]; rfl
  refine ⟨_,move.trans back,rfl,?_,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

theorem scanUnit (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let r := search s.mem lo hi a n
    ∃ t, UnitRun q s t r.cost ∧ t.pc = atPC p 21 ∧
      RegsPreserved [.x9,.x18,.x26] s t ∧ t.getReg .x26 = flag s r.found ∧
      t.mem = (mark s (a+32*n) r.found).mem := by
  induction n generalizing a s with
  | zero => exact ⟨_,block10 site q pc (test hc pc ptr stop ok),rfl,fun _ _ => MachineState.getReg_setPC,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u, ops, jump, keep, mem⟩ := probe q site hc pc ptr stop al ok l h
    have cur := (keep .x9 (by decide)).trans ptr
    have dst := (keep .x8 (by decide)).trans stop
    dsimp only
    rw [search]
    by_cases eq : Same s.mem a lo hi
    · rw [if_pos eq] at jump ⊢
      obtain ⟨t, run, done, regs, found, mark'⟩ := hit hc jump cur dst
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [probeCost, if_pos eq.1] at ops
      exact ⟨t,ops.trans (block15 site q jump run),done,keep.trans regs (by decide) (by decide),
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
      refine ⟨t,(ops.trans (block19 site q jump more)).trans run,done,
        r.trans regs' (by decide) (fun _ hr => hr),?_,mark'.trans (mark_congr e _ _)⟩
      rw [found]
      dsimp only
      cases (search s.mem lo hi (a+32) n).found with
      | none => exact r .x26 (by decide)
      | some _ => rfl

theorem scanPrefix (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let r := search s.mem lo hi a n
    ∃ t, Prefix SignerLog.image q ownerStop s t r.cost ∧ t.pc = atPC p 21 ∧
      RegsPreserved [.x9,.x18,.x26] s t ∧ t.getReg .x26 = flag s r.found ∧
      t.mem = (mark s (a+32*n) r.found).mem := by
  obtain ⟨t,run,pc,regs,flag,mem⟩ := scanUnit q site hc pc ptr stop al ok l h
  exact ⟨t,run.prefixRun,pc,regs,flag,mem⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
variable {s t : MachineState} {p : Word} {a b f n k v : Nat}

private theorem init (hc : CodeAt image p code) (pc : s.pc = atPC p 7)
    (ptr : s.getReg .x8 = w b) (al : b%8 = 0) (ok : b+32 ≤ 2^24) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = atPC p 10 ∧
      RegsPreserved [.x18] s t ∧ t.mem = (label s b).mem := by
  have mask := nextPC hc 7 (inst := .ANDI .x18 .x15 255)
    (t := s.setReg .x18 (s.getReg .x15 &&& 255#64)) pc rfl rfl rfl
  let u := (s.setReg .x18 (s.getReg .x15 &&& 255#64)).setPC (atPC p 8)
  have tag := nextPC hc 8 (s := u) rfl
    (save u .x8 .x18 24 ptr (k := 24) rfl ⟨by omega,by omega⟩) rfl rfl
  let v := (store u (b+24) (byte s)).setPC (atPC p 9)
  have clear := nextPC hc 9 (s := v) rfl
    (save v .x8 .x0 28 ptr (k := 28) rfl ⟨by omega,by omega⟩) rfl rfl
  refine ⟨_,(mask.trans tag).trans clear,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

private theorem advance (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (pc : s.pc = atPC p 21)
    (ptr : s.getReg .x8 = w b) (frame : s.getReg .x4 = w f)
    (ok : Valid (f+4)) (room : b+32 ≤ 2^24) :
    ∃ t, UnitRun q s t (exitCost s) ∧ t.pc = dispatch s p ∧
      RegsPreserved [.x8] s t ∧ t.getReg .x8 = w (b+32) ∧
      t.mem = (store s (f+4) (b+32)).mem := by
  have move := nextPC hc 21 (inst := .ADDI .x8 .x8 32)
    (t := s.setReg .x8 (w (b+32))) pc (by
      rw [classify_sound (m := .alu .x8 .add (.reg .x8) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x8 (w (b+32))).setPC (atPC p 22)
  have put := nextPC hc 22 (s := u) rfl (save u .x4 .x8 4 frame (k := 4) rfl ok) rfl rfl
  rw [show u.getReg .x8 = w (b+32) from rfl,small room] at put
  let v := (store u (f+4) (b+32)).setPC (atPC p 23)
  have branch : Steps image v 1 1 (v.setPC (if s.getReg .x7 = 0 then resumePC p else atPC p 24)) := by
    refine single hc 23 (inst := .BEQ .x7 .x0 (-280)) rfl ?_ rfl rfl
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
    exact ⟨_, block21 site q pc ((move.trans put).trans branch),rfl,fun r hr => kept r hr,rfl,rfl⟩
  · next h =>
    rw [if_neg h] at branch
    let y := v.setPC (atPC p 24)
    have jump : Steps image y 1 1 (y.setPC (seekPC p)) := by
      refine single hc 24 (inst := .JAL .x0 (-356)) rfl ?_ rfl rfl
      change some (y.setPC (atPC p 24 + signExtend21 (-356))) = _
      unfold atPC seekPC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
    exact ⟨_, (block21 site q pc ((move.trans put).trans branch)).trans (block24 site q rfl jump),rfl,fun r hr => kept r hr,rfl,rfl⟩

private theorem store_congr (e : t.mem = s.mem) (a v : Nat) :
    (store t a v).mem = (store s a v).mem := by
  simp only [store, MachineState.setWord32,MachineState.setMem,MachineState.getMem,e]

private theorem older (s : MachineState) (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (z : Word) (hz : z.toNat < a+32*n) :
    (label s (a+32*n)).mem z = s.mem z := by
  unfold label
  exact (mem_other _ _ ⟨by omega,by omega⟩ z (by omega)).trans
    (mem_other _ _ ⟨by omega,by omega⟩ z (by omega))

theorem finishUnit (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (r : Returned s p f a n) :
    ∃ t, UnitRun q s t (cost s a n) ∧ Done s t p f a n := by
  have al := r.records
  have sep := r.apart
  have room := r.room
  have fa := r.align
  obtain ⟨u, first, begin', keep, mem⟩ := init hc r.pc r.dst (by omega) room
  have scan' := scanUnit q site hc begin' ((keep _ (by decide)).trans r.start)
    ((keep _ (by decide)).trans r.dst) al room (keep _ (by decide)) (keep _ (by decide))
  have same : search u.mem (s.getReg .x15) (s.getReg .x16) a n = lookup s a n := by
    rw [mem]
    exact search_congr (fun z _ hz => older s al room z hz) (by omega)
  dsimp only at scan'
  rw [same] at scan'
  obtain ⟨v, middle, end', regs, twins, mem'⟩ := scan'
  have both : RegsPreserved [.x9,.x18,.x26] s v :=
    keep.trans regs (by decide) (fun _ h => h)
  obtain ⟨t, last, done, rest, dst, result⟩ :=
    advance q site hc end' ((both _ (by decide)).trans r.dst) ((both _ (by decide)).trans r.frame)
      ⟨by omega,by omega⟩ room
  have branch := both .x7 (by decide)
  unfold exitCost at last
  unfold dispatch at done
  rw [branch] at last done
  refine ⟨t,((block7 site q r.pc first).trans middle).trans last,done,both.trans rest (by decide) (by decide),
    dst,?_,result.trans (store_congr (mem'.trans (mark_congr mem _ _)) _ _)⟩
  rw [rest _ (by decide), twins]
  cases (lookup s a n).found with
  | none => exact keep .x26 (by decide)
  | some _ => rfl

theorem finishPrefix (q : Hash) (site : OwnerMenu.Site p) (hc : CodeAt image p code) (r : Returned s p f a n) :
    ∃ t, Prefix SignerLog.image q ownerStop s t (cost s a n) ∧ Done s t p f a n := by
  obtain ⟨t,run,done⟩ := finishUnit q site hc r
  exact ⟨t,run.prefixRun,done⟩
end

end Alias29.U2752.Signer.OwnerTip.Installed
