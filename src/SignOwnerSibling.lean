import SignOwnerFirstMenu

/-! Read the parent links of the first two leaves and the second
leaf's frame directly from the final row of allocation stores. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {i n m cap : Nat}

def parentPtr (i : Nat) := ((atByte i >>> (1 : Nat)) <<< (6 : Nat)) + 0x101000

def Linked (i : Nat) (s : MachineState) : Prop :=
  rd s i 16#64 1 = (parentPtr i).truncate 32

private theorem other (old x : Word) :
    extractWord32 (StoreKind.w.merge old 0 x) 1 = extractWord32 old 1 :=
  (extractWord32_replaceWord32_other old _).1

private theorem high (old x : Word) :
    extractWord32 (StoreKind.w.merge old 4 x) 1 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).2

theorem Effect.linked (store : Effect (body true) s t) (c : Cursor i s)
    (heap : s.getReg .x13 = 0x101000) :
    Linked i t ∧ t.getReg .x14 = s.getReg .x14 + 1 := by
  obtain ⟨r,run,eq⟩ := store
  have same : r = lastRow.res := Option.some.inj (run.symm.trans lastRow)
  rw [same] at eq
  rw [eq]
  refine ⟨?_,rfl⟩
  simp +decide only [Linked,rd,SymState.toState_getMem,lastRow.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,c.ptr,c.reg,heap,BitVec.add_right_inj,if_false,if_true,
    other,high]
  try rfl

theorem Prior.linked (g : Prior (i+1) s t) (f : Linked i s) : Linked i t := by
  have lt : (framePtr i + 16#64).toNat < 0x101000 + 64*(i+1) := by
    rw [BitVec.toNat_add,framePtr,atByte,BitVec.toNat_ofNat,show (16#64).toNat = 16 from rfl]
    exact lt_of_le_of_lt (Nat.mod_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega))
  rw [Linked,rd,g _ lt]; exact f

theorem RowTrace.linked (walk : RowTrace true n i m s t)
    (valid : Layout (test true n) (.reg .x16) (.reg .x17))
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (pos : 0 < m) : Linked i t := by
  cases walk with
  | nil => omega
  | @cons i m s a b t c lt store check rest =>
    have changed := (store.move c lt).1
    obtain ⟨mem,_,_,base,_,reg,tg⟩ := check.layout valid
    have later := (rest.installed valid (base.trans (changed.base.trans heap))
      (reg.trans (changed.records.trans records)) (tg.trans (changed.tags.trans tags))).1
    have keep : Prior (i+1) a b := fun x _ => congrFun mem x
    exact later.prior.linked (keep.linked (store.linked c heap).1)

structure Siblings (i : Nat) (a : Word) (cap : Nat) (t : MachineState) : Prop where
  left : Linked i t
  right : Linked (i+1) t
  frame : Face (i+1) true (advance a (atByte (32*cap)) (atByte (4*cap))) (atByte (32*cap)) 1 t

theorem RowTrace.siblings (walk : RowTrace true n i m s t)
    (valid : Layout (test true n) (.reg .x16) (.reg .x17))
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (id : s.getReg .x14 = 0) (pos : 2 ≤ m) :
    Siblings i (s.getReg .x9) cap t := by
  have left := walk.linked valid heap records tags (by omega)
  cases walk with
  | nil => omega
  | @cons i m s a b t c lt store check rest =>
    obtain ⟨changed,inc⟩ := store.move c lt
    obtain ⟨_,_,ptr,base,owner,reg,tg⟩ := check.layout valid
    have h := base.trans (changed.base.trans heap)
    have r := reg.trans (changed.records.trans records)
    have d := tg.trans (changed.tags.trans tags)
    have face := (rest.installed valid h r d).2.2 (by omega)
    have next := owner.trans (store.linked c heap).2
    rw [ptr,inc,records,tags,next,id] at face
    exact ⟨left,rest.linked valid h r d (by omega),face⟩

def LastPair : List Nat → Nat → Word → MachineState → Prop
  | [],_,_,_ => True
  | [c],i,a,t => Siblings i a c t
  | c::d::cs,i,a,t => LastPair (d::cs) (2*i) (rowEnd a c i) t

theorem RowsTrace.lastPair {rs : List Row} {cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (pos : 0 < i) (deep : cs.length = 1 → 2 ≤ i)
    (heap : s.getReg .x13 = 0x101000) (id : s.getReg .x14 = 0) :
    LastPair cs i (s.getReg .x9) t := by
  induction trace generalizing cs with
  | nil =>
    cases cs with
    | nil => exact True.intro
    | cons => exact False.elim valid
  | @cons i s v w t r rs prep walk rest ih =>
    cases cs with
    | nil => exact False.elim valid
    | cons c cs =>
      rw [Schedule] at valid
      obtain ⟨setup,guard,last,valid⟩ := valid
      obtain ⟨_,_,ptr,base,owner,b,d⟩ := prep.layout setup
      cases cs with
      | nil =>
        cases rest with
        | nil =>
          rw [last] at walk guard
          have siblings := walk.siblings guard (base.trans heap) b d (owner.trans id) (deep rfl)
          rw [ptr] at siblings
          exact siblings
        | cons => exact False.elim valid
      | cons c' cs =>
        obtain ⟨changed,endAt,_⟩ := walk.installed guard (base.trans heap) b d
        have more := ih valid (by omega) (by omega) (changed.base.trans (base.trans heap))
          ((changed.number last).trans (owner.trans id))
        rw [endAt,ptr] at more
        exact more

theorem LastPair.keep {cs : List Nat} {a : Word} (f : LastPair cs i a s) (mem : t.mem = s.mem) :
    LastPair cs i a t := by
  induction cs generalizing i a with
  | nil => exact True.intro
  | cons c cs ih =>
    cases cs with
    | nil =>
      rw [LastPair] at f ⊢
      have x : Prior (i+1) s t := fun z _ => congrFun mem z
      have y : Prior (i+1+1) s t := fun z _ => congrFun mem z
      exact ⟨x.linked f.left,y.linked f.right,y.face (by omega) f.frame⟩
    | cons => exact ih f

theorem Installed.lastPair {h : Height} (initial : Installed h t) :
    LastPair (capacity h) 1 0x104000 t := by
  obtain ⟨v,w,trace,a,b,c,_,_,mem⟩ := initial
  have pair := trace.lastPair (schedule h) (by decide) (by cases h <;> decide) b c
  rw [a] at pair
  exact pair.keep mem

end Alias29.U2752.Signer.Scan.Stores.Owner
