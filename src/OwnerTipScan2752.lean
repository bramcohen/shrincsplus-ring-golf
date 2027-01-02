import OwnerTipCode2752

/-! Exact first-match scan of the older 32-byte owner records. -/

namespace Alias29.U2752.Signer.OwnerTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

variable {s t : MachineState} {p lo hi : Word} {a b n : Nat}

def Same (m : Word → Word) (a : Nat) (lo hi : Word) :=
  m (w a) = lo ∧ m (w (a+8)) = hi

instance (m : Word → Word) (a : Nat) (lo hi : Word) : Decidable (Same m a lo hi) := by
  unfold Same
  infer_instance

def probeCost (m : Word → Word) (a : Nat) (lo : Word) := if m (w a) = lo then 5 else 3

structure Plan where
  cost : Nat
  found : Option Nat

def search (m : Word → Word) (lo hi : Word) : Nat → Nat → Plan
  | _, 0 => ⟨1,none⟩
  | a, n+1 =>
    if Same m a lo hi then ⟨9,some a⟩ else
      let r := search m lo hi (a+32) n
      ⟨probeCost m a lo + 2 + r.cost, r.found⟩

def mark (s : MachineState) (b : Nat) : Option Nat → MachineState
  | none => s
  | some a => store (store s (a+28) 1) (b+28) 1

theorem mark_congr (e : t.mem = s.mem) (b : Nat) (m : Option Nat) :
    (mark t b m).mem = (mark s b m).mem := by
  cases m <;> simp only [mark,store,MachineState.setWord32,MachineState.setMem,
    MachineState.getMem,e]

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

private theorem probe (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*(n+1)))
    (al : a%8 = 0) (ok : a+32*(n+1)+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let k := probeCost s.mem a lo
    ∃ t, Steps image s k k t ∧ t.pc = (if Same s.mem a lo hi then atPC p 15 else atPC p 19) ∧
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

def flag (s : MachineState) : Option Nat → Word
  | none => s.getReg .x26
  | some _ => 1

theorem scan (hc : CodeAt image p code) (pc : s.pc = atPC p 10)
    (ptr : s.getReg .x9 = w a) (stop : s.getReg .x8 = w (a+32*n))
    (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (l : s.getReg .x15 = lo) (h : s.getReg .x16 = hi) :
    let r := search s.mem lo hi a n
    ∃ t, Steps image s r.cost r.cost t ∧ t.pc = atPC p 21 ∧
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

variable {m m' : Word → Word} {i : Nat}

/-- Changing the new record does not affect the scan of the older records. -/
theorem search_congr (eq : ∀ z : Word, a ≤ z.toNat → z.toNat < a+32*n → m' z = m z)
    (small : a+32*n ≤ 2^24) :
    search m' lo hi a n = search m lo hi a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have tail := ih (a := a+32) (fun z lo hi => eq z (by omega) (by omega)) (by omega)
    have here : (w a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    have more : (w (a+8)).toNat = a+8 := bv_ofNat_toNat_of_lt (by omega)
    have low := eq (w a) (by omega) (by omega)
    have high := eq (w (a+8)) (by omega) (by omega)
    simp only [search, Same, probeCost, low, high, tail]

theorem search_bound : (search m lo hi a n).cost ≤ 7*n+2 := by
  induction n generalizing a with
  | zero => simp [search]
  | succ n ih =>
    rw [search]
    split
    · dsimp only; omega
    · have bound := ih (a := a+32)
      dsimp only [probeCost]
      split <;> omega

theorem search_found (found : (search m lo hi a n).found = some i) :
    a ≤ i ∧ i+32 ≤ a+32*n ∧ (i-a)%32 = 0 ∧ Same m i lo hi := by
  induction n generalizing a with
  | zero => simp [search] at found
  | succ n ih =>
    rw [search] at found
    split at found
    · next h =>
        have eq : a = i := Option.some.inj found
        subst i
        exact ⟨le_rfl,by omega,by omega,h⟩
    · obtain ⟨_, _, _, same⟩ := ih (a := a+32) found
      exact ⟨by omega,by omega,by omega,same⟩

theorem search_none_iff :
    (search m lo hi a n).found = none ↔ ∀ j, j < n → ¬Same m (a+32*j) lo hi := by
  induction n generalizing a with
  | zero => simp [search]
  | succ n ih =>
    rw [search]
    split
    · next h =>
        exact ⟨by simp,fun no => absurd h (no 0 (by omega))⟩
    · next h =>
        dsimp only
        rw [ih]
        constructor
        · rintro tail (_|j) hj
          · exact h
          · rw [show a+32*(j+1) = a+32+32*j by omega]
            exact tail j (by omega)
        · intro all j hj
          rw [show a+32+32*j = a+32*(j+1) by omega]
          exact all (j+1) (by omega)

/-- If several earlier records agree, the scan stops at the first one. -/
theorem search_least (found : (search m lo hi a n).found = some i)
    {j : Nat} (hj : j < n) (match' : Same m (a+32*j) lo hi) : i ≤ a+32*j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [search] at found
    split at found
    · have eq : a = i := Option.some.inj found
      omega
    · next miss =>
      cases j with
      | zero => exact absurd match' miss
      | succ j =>
        rw [show a+32*(j+1) = a+32+32*j by omega] at match' ⊢
        exact ih found (by omega) match'

end Alias29.U2752.Signer.OwnerTip
