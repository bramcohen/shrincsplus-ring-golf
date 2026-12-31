import SignLogOwnerDispatchTree2752

/-! See SignLogA5InnerHeaders2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t u : MachineState} {i j k n cap d : Nat} {h : Height}

def initialWord (d : Nat) := atByte (0x10000000*(d-1)+0x600)

def header : List Row → Nat → Nat → Word
  | [],_,_ => 0
  | _::rs,i,j => if j < 2*i then initialWord rs.length + atByte ((j-i)*65536)
    else header rs (2*i) j

def Installed (h : Height) (s : MachineState) :=
  ∀ j, 1 ≤ j → j < h.count → s.getMem (framePtr j+32) = header (rows h) 1 j

def seeded (ws : Code) (d : Nat) : Prop :=
  match symRun {} ws 0x1000 ws.length with
  | none => False
  | some a => a.st.regs.r18 = .c (initialWord d) ∧ a.st.regs.r19 = .c 65536

def steady (n : Nat) : Prop :=
  match symRun {} (test false n) 0x1000 (test false n).length with
  | none => False
  | some a => a.st.regs.r18 = .reg .x18 ∧ a.st.regs.r19 = .reg .x19

def Plan : List Row → Nat → Nat → Prop
  | [],i,lim => lim ≤ i
  | r::rs,i,lim =>
    (i < lim → r.leaf = false ∧ seeded r.setup rs.length ∧ steady (2*i)) ∧ Plan rs (2*i) lim

theorem plan (h : Height) : Plan (rows h) 1 h.count := by
  cases h <;> repeat' refine And.intro (fun lt => ?_) ?_
  all_goals first
    | exact ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    | exact False.elim (by revert lt; decide)
    | rw [Plan]; decide

theorem residue {rs : List Row} (ok : Plan rs i n) (hi : j < n) (lo : i ≤ j) :
    (header rs i j).toNat % 4096 = 1536 := by
  induction rs generalizing i with
  | nil => rw [Plan] at ok; omega
  | cons r rs ih =>
    rw [Plan] at ok
    rw [header]
    split
    · rw [initialWord,atByte,atByte,← BitVec.ofNat_add,BitVec.toNat_ofNat]
      omega
    · exact ih ok.2 (by omega)

theorem prep {ws : Code} (e : Effect ws s t) (ok : seeded ws d) :
    t.getReg .x18 = initialWord d ∧ t.getReg .x19 = 65536 := by
  obtain ⟨r,run,out⟩ := e
  rw [seeded,run] at ok
  rw [out]
  simp only [SymState.toState_getReg,RegFile.get,ok.1,ok.2,E.eval,and_self]

theorem step (a : Effect (body false) s t) (c : Cursor i s)
    (b : Effect (test false n) t u) (ok : steady n) :
    t.getMem (framePtr i+32) = s.getReg .x18 ∧
    u.getReg .x18 = s.getReg .x18 + s.getReg .x19 ∧ u.getReg .x19 = s.getReg .x19 := by
  obtain ⟨r,run,eq⟩ := a
  have ident : r = inner.res := Option.some.inj (run.symm.trans inner)
  rw [ident] at eq
  obtain ⟨r,run,out⟩ := b
  rw [steady,run] at ok
  rw [out]
  simp only [SymState.toState_getReg,RegFile.get,ok.1,ok.2,E.eval]
  rw [eq]
  refine ⟨?_,rfl,rfl⟩
  simp +decide only [SymState.toState_getMem,inner.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,c.ptr,c.reg,BitVec.add_right_inj,if_false,if_true]

theorem earlier (keep : Prior n s t) (lt : i < n) :
    t.getMem (framePtr i+32) = s.getMem (framePtr i+32) := by
  apply keep
  have small : (32 : Word).toNat < 64 := by decide
  rw [BitVec.toNat_add,framePtr,atByte,BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega))

theorem row (walk : RowTrace false n i k s t)
    (valid : Layout (test false n) (.reg .x16) (.reg .x17)) (ok : steady n)
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (inc : s.getReg .x19 = 65536)
    (lt : j < k) :
    t.getMem (framePtr (i+j)+32) = s.getReg .x18 + atByte (j*65536) := by
  induction walk generalizing j with
  | nil => omega
  | @cons i k s a b t c bound store check rest ih =>
    have changed := (store.move c bound).1
    obtain ⟨mem,_,_,base,_,reg,tg⟩ := check.layout valid
    have h := base.trans (changed.base.trans heap)
    have x := reg.trans (changed.records.trans records)
    have y := tg.trans (changed.tags.trans tags)
    obtain ⟨head,add,same⟩ := step store c check ok
    cases j with
    | zero =>
      have later := (rest.installed valid h x y).1
      have keep : Prior (i+1) a b := fun z _ => congrFun mem z
      rw [Nat.add_zero,earlier (keep.trans later.prior le_rfl) (by omega),head,
        Nat.zero_mul,show atByte 0 = 0#64 from rfl,BitVec.add_zero]
    | succ j =>
      have tail := ih (j := j) h x y (same.trans inc) (by omega)
      rw [show i+j.succ = i+1+j by omega,tail,add,inc,BitVec.add_assoc,
        BitVec.add_comm (65536 : Word),Nat.succ_mul,atByte,atByte,BitVec.ofNat_add] <;> rfl

theorem fromTrace {rs : List Row} {cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (ok : Plan rs i k) (pos : 0 < i)
    (heap : s.getReg .x13 = 0x101000) (id : cs ≠ [] → s.getReg .x14 = 0)
    (lo : i ≤ j) (hi : j < k) :
    t.getMem (framePtr j+32) = header rs i j := by
  induction trace generalizing cs with
  | nil => rw [Plan] at ok; omega
  | @cons i s v w t r rs setup walk rest ih =>
    cases cs with
    | nil => exact False.elim valid
    | cons c cs =>
      rw [Schedule] at valid
      rw [Plan] at ok
      obtain ⟨lay,guard,_,tail⟩ := valid
      obtain ⟨active,seed,tested⟩ := ok.1 (by omega)
      obtain ⟨_,_,_,base,owner,b,d⟩ := setup.layout lay
      have changed := (walk.installed guard (base.trans heap) b d).1
      have next : cs ≠ [] → w.getReg .x14 = 0 :=
        fun _ => (changed.number active).trans (owner.trans (id (by simp)))
      have frame := changed.base.trans (base.trans heap)
      rw [header]
      split
      next here =>
        have prior := (rest.installed tail (by omega) frame next).1
        rw [earlier prior here]
        rw [active] at walk guard
        obtain ⟨head,inc⟩ := prep setup seed
        obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
        rw [row walk guard tested (base.trans heap) b d inc (show a < i by omega),
          head,Nat.add_sub_cancel_left]
      next later => exact ih tail ok.2 (by omega) frame next (by omega)

theorem installed (trace : RowsTrace (rows h) 1 s t)
    (heap : s.getReg .x13 = 0x101000) (id : s.getReg .x14 = 0) (keep : Prior 128 t u) :
    Installed h u := by
  intro j lo hi
  have := Heap.width h
  rw [earlier keep (show j < 128 by omega)]
  exact fromTrace trace (layout h) (plan h) (by decide) heap (fun _ => id) lo hi

#print axioms plan
#print axioms residue
#print axioms prep
#print axioms step
#print axioms earlier
#print axioms row
#print axioms fromTrace
#print axioms installed
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders
