import SignLogA5MenuPair2752

/-! See SignLogA5TipAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open Signer (OwnerMenu OwnerTip)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

-- Image-parametric instruction rules adapted from OwnerTipCode and OwnerTipScan.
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

private theorem lowTest (hc : CodeAt im p code) (pc : s.pc = atPC p 11)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (w a) = lo then atPC p 13 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have load := nextAt hc 11 pc
    (loadWord s (k := 0) 0 ptr rfl al (by omega)) rfl rfl
  let u := (s.setReg .x18 (s.getMem (w a))).setPC (atPC p 12)
  have branch : Steps im u 1 1
      (u.setPC (if s.getMem (w a) = lo then atPC p 13 else atPC p 19)) := by
    refine stepAt hc 12 (inst := .BNE .x18 .x15 28) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x18 .x15 28) rfl, Micro.exec, CmpOp.eval,
      show u.getReg .x15 = lo from l, show u.pc = atPC p 12 from rfl, plus,
      if_congr bne_iff_ne rfl rfl, ite_not,
      show atPC p 12 + 28 = atPC p 19 by unfold atPC; rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨_,load.trans branch,rfl,?_,rfl⟩
  intro i h
  cases i <;> first | exact absurd (by decide) h | rfl

private theorem highTest (hc : CodeAt im p code) (pc : s.pc = atPC p 13)
    (ptr : s.getReg .x9 = w a) (al : a%8 = 0) (ok : a+32 ≤ 2^24)
    (h : s.getReg .x16 = hi) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getMem (w (a+8)) = hi then atPC p 15 else atPC p 19) ∧
      RegsPreserved [.x18] s t ∧ t.mem = s.mem := by
  have load := nextAt hc 13 pc
    (loadWord s (k := 8) 8 ptr rfl (by omega) (by omega)) rfl rfl
  let u := (s.setReg .x18 (s.getMem (w (a+8)))).setPC (atPC p 14)
  have branch : Steps im u 1 1
      (u.setPC (if s.getMem (w (a+8)) = hi then atPC p 15 else atPC p 19)) := by
    refine stepAt hc 14 (inst := .BNE .x18 .x16 20) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x18 .x16 20) rfl, Micro.exec, CmpOp.eval,
      show u.getReg .x16 = hi from h, show u.pc = atPC p 14 from rfl, plus,
      if_congr bne_iff_ne rfl rfl, ite_not,
      show atPC p 14 + 20 = atPC p 19 by unfold atPC; rw [BitVec.add_assoc]; rfl]
    rfl
  refine ⟨_,load.trans branch,rfl,?_,rfl⟩
  intro i hr
  cases i <;> first | exact absurd (by decide) hr | rfl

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

#print axioms stepAt
#print axioms nextAt
#print axioms scanAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
