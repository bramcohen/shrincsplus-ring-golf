import SignOwnerNeighbors

/-! Recover the parent links and moduli of internal nodes. The first
frame of the final internal row also stores the header for the first
two-record hash. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {i n m cap d : Nat}

structure Inner (i m d : Nat) (s : MachineState) : Prop where
  link : Linked i s
  modulus : rd s i 8#64 1 = (atByte m).truncate 32
  header : d = 1 → s.getMem (framePtr i + 32#64) = 0x600

private theorem other (old x : Word) :
    extractWord32 (StoreKind.w.merge old 0 x) 1 = extractWord32 old 1 :=
  (extractWord32_replaceWord32_other old _).1

private theorem high (old x : Word) :
    extractWord32 (StoreKind.w.merge old 4 x) 1 = x.truncate 32 :=
  (extractWord32_replaceWord32_same old _).2

theorem Effect.innerFields (store : Effect (body false) s t) (c : Cursor i s)
    (heap : s.getReg .x13 = 0x101000) (div : s.getReg .x15 = atByte m)
    (hdr : d = 1 → s.getReg .x18 = 0x600) : Inner i m d t := by
  obtain ⟨r,run,eq⟩ := store
  have same : r = inner.res := Option.some.inj (run.symm.trans inner)
  rw [same] at eq
  rw [eq]
  constructor
  all_goals
    simp +decide only [Linked,rd,SymState.toState_getMem,inner.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,BinOp.eval,c.ptr,c.reg,heap,div,BitVec.add_right_inj,if_false,if_true,
      other,high]
  all_goals first | exact hdr | rfl

theorem Prior.innerFields {j : Nat} (keep : Prior j s t) (lt : i < j)
    (a : Inner i m d s) : Inner i m d t := by
  have eq (off : Word) (small : off.toNat < 64) :
      t.getMem (framePtr i+off) = s.getMem (framePtr i+off) := by
    apply keep
    rw [BitVec.toNat_add,framePtr,atByte,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega))
  constructor
  · rw [Linked,rd,eq _ (by decide)]; exact a.link
  · rw [rd,eq _ (by decide)]; exact a.modulus
  · rw [eq _ (by decide)]; exact a.header

def FieldsSet (code : Code) (m d : Nat) : Prop :=
  match symRun {} code 0x1000 code.length with
  | none => False
  | some r => r.st.regs.r15 = .c (atByte m) ∧ (d = 1 → r.st.regs.r18 = .c 0x600)

theorem Effect.fieldsSet {ws : Code} (e : Effect ws s t) (valid : FieldsSet ws m d) :
    t.getReg .x15 = atByte m ∧ (d = 1 → t.getReg .x18 = 0x600) := by
  obtain ⟨r,run,eq⟩ := e
  rw [FieldsSet,run] at valid
  rw [eq]
  refine ⟨?_,?_⟩
  · simp only [SymState.toState_getReg,RegFile.get,valid.1,E.eval]
  · intro hd
    simp only [SymState.toState_getReg,RegFile.get,valid.2 hd,E.eval]

theorem RowTrace.innerFields {k : Nat} (walk : RowTrace false n i k s t)
    (valid : Layout (test false n) (.reg .x16) (.reg .x17))
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (div : s.getReg .x15 = atByte m)
    (hdr : d = 1 → s.getReg .x18 = 0x600) (pos : 0 < k) : Inner i m d t := by
  cases walk with
  | nil => omega
  | @cons i k s a b t c lt store check rest =>
    have changed := (store.move c lt).1
    obtain ⟨mem,_,_,base,_,reg,tg⟩ := check.layout valid
    have later := (rest.installed valid (base.trans (changed.base.trans heap))
      (reg.trans (changed.records.trans records)) (tg.trans (changed.tags.trans tags))).1
    have keep : Prior (i+1) a b := fun x _ => congrFun mem x
    exact (keep.trans later.prior le_rfl).innerFields (by omega) (store.innerFields c heap div hdr)

def moduli : Height → List Nat
  | .four => [128,512,512,256,0]
  | .five => [128,512,512,16,256,0]
  | .six => [128,512,512,16,16,256,0]

def SetupFields : List Row → List Nat → Prop
  | [],[] => True
  | r::rs,m::ms => FieldsSet r.setup m ms.length ∧ SetupFields rs ms
  | _,_ => False

theorem setupFields (h : Height) : SetupFields h.rows (moduli h) := by
  cases h <;> repeat' first | refine And.intro (And.intro rfl ?_) ?_ | exact True.intro
  all_goals intro e; first | rfl | contradiction

def Headers : List Nat → Nat → MachineState → Prop
  | [],_,_ => True
  | m::ms,i,t => (ms ≠ [] → Inner i m ms.length t) ∧ Headers ms (2*i) t

theorem RowsTrace.headers {rs : List Row} {ms cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (values : SetupFields rs ms) (pos : 0 < i)
    (heap : s.getReg .x13 = 0x101000) (id : cs ≠ [] → s.getReg .x14 = 0) :
    Headers ms i t := by
  induction trace generalizing ms cs with
  | nil =>
    cases ms with
    | nil => exact True.intro
    | cons => exact False.elim values
  | @cons i s v w t r rs prep walk rest ih =>
    cases ms with
    | nil => exact False.elim values
    | cons m ms =>
      cases cs with
      | nil => exact False.elim valid
      | cons c cs =>
        rw [Schedule] at valid
        rw [SetupFields] at values
        obtain ⟨setup,guard,last,valid⟩ := valid
        obtain ⟨_,_,_,base,owner,b,d⟩ := prep.layout setup
        obtain ⟨div,hdr⟩ := prep.fieldsSet values.1
        have changed := (walk.installed guard (base.trans heap) b d).1
        have next : cs ≠ [] → w.getReg .x14 = 0 := by
          intro ne
          have h : r.leaf = false := by rw [last]; cases cs <;> first | contradiction | rfl
          exact (changed.number h).trans (owner.trans (id (by simp)))
        have k := changed.base.trans (base.trans heap)
        refine ⟨?_,ih valid values.2 (by omega) k next⟩
        intro ne
        have child : cs ≠ [] := by
          intro eq
          rw [eq] at valid
          have tail := values.2
          cases rs <;> cases ms <;> contradiction
        have active : r.leaf = false := by rw [last]; cases cs <;> first | contradiction | rfl
        rw [active] at walk guard
        have prior := (rest.installed valid (by omega) k next).1
        exact prior.innerFields (by omega)
          (walk.innerFields guard (base.trans heap) b d div hdr pos)

theorem Headers.keep {ms : List Nat} (a : Headers ms i s) (mem : t.mem = s.mem) :
    Headers ms i t := by
  induction ms generalizing i with
  | nil => exact True.intro
  | cons m ms ih =>
    have keep : Prior (i+1) s t := fun x _ => congrFun mem x
    rw [Headers] at a
    exact ⟨fun ne => keep.innerFields (by omega) (a.1 ne),ih a.2⟩

theorem Installed.headers {h : Height} (inst : Installed h t) :
    Headers (moduli h) 1 t := by
  obtain ⟨_,_,trace,_,heap,id,_,_,mem⟩ := inst
  exact (trace.headers (schedule h) (setupFields h) (by decide) heap (fun _ => id)).keep mem

end Alias29.U2752.Signer.Scan.Stores.Owner
