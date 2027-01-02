import SignOwnerFrameLoads

/-! Recover the exact starting list address on each level from the
frame allocation. Every node reserves two lists of 32-byte labels
and two arrays of 4-byte tags. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {i n m cap : Nat} {leaf : Bool}

def Layout (ws : Code) (b d : E) : Prop :=
  match symRun {} ws 0x1000 ws.length with
  | none => False
  | some a =>
    let r := a.st.regs
    (a.st.mem,r.r5,r.r10,r.r11,r.r12,r.r9,r.r13,r.r14,r.r16,r.r17) =
      ([],.reg .x5,.reg .x10,.reg .x11,.reg .x12,.reg .x9,.reg .x13,.reg .x14,b,d)

theorem Effect.layout {ws : Code} {b d : E} (e : Effect ws s t) (valid : Layout ws b d) :
    t.mem = s.mem ∧ ports t = ports s ∧ t.getReg .x9 = s.getReg .x9 ∧
    t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
    t.getReg .x16 = b.eval s ∧ t.getReg .x17 = d.eval s := by
  obtain ⟨r,run,out⟩ := e
  rw [Layout,run] at valid
  simp only [Prod.mk.injEq] at valid
  obtain ⟨mem,five,ten,eleven,twelve,nine,heap,id,records,tags⟩ := valid
  rw [out]
  refine ⟨?_,?_⟩
  · funext a
    change memEval s r.st.mem a = _
    rw [mem]; rfl
  · simp only [ports,SymState.toState_getReg,RegFile.get,five,ten,eleven,twelve,nine,heap,
      id,records,tags,E.eval,and_self]

def capacity (h : Height) : List Nat :=
  [0,9667,2319,1183] ++ match h with
  | .four => [616]
  | .five => [162,274]
  | .six => [162,77,211]

def rowEnd (a : Word) (cap n : Nat) := a + atByte (n * (72 * cap))

theorem rowEnd_succ (a : Word) (cap n : Nat) :
    rowEnd (advance a (atByte (32*cap)) (atByte (4*cap))) cap n = rowEnd a cap (n+1) := by
  simp only [rowEnd,advance,atByte,BitVec.add_assoc]
  congr 1
  simp only [← BitVec.ofNat_add]
  rw [Nat.succ_mul n (72 * cap)]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem Moving.thenMove {j : Nat} (a : Moving i leaf s t) (b : Moving j leaf t u) (lt : i ≤ j) :
    Moving i leaf s u :=
  ⟨a.prior.trans b.prior lt,b.keep.trans a.keep,b.base.trans a.base,
    fun h => (b.number h).trans (a.number h),b.records.trans a.records,b.tags.trans a.tags⟩

theorem RowTrace.installed (walk : RowTrace leaf n i m s t)
    (valid : Layout (test leaf n) (.reg .x16) (.reg .x17))
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) :
    Moving i leaf s t ∧ t.getReg .x9 = rowEnd (s.getReg .x9) cap m ∧
    (0 < m → Face i leaf (s.getReg .x9) (atByte (32*cap)) (s.getReg .x14) t) := by
  induction walk with
  | nil =>
    exact ⟨⟨fun _ _ => rfl,rfl,rfl,fun _ => rfl,rfl,rfl⟩,
      by rw [rowEnd,Nat.zero_mul]; exact (BitVec.add_zero _).symm,by omega⟩
  | @cons i m s a b t c lt store check _ ih =>
    obtain ⟨changed,inc⟩ := store.move c lt
    obtain ⟨mem,keep,ptr,base,id,reg,tg⟩ := check.layout valid
    have skip : Moving (i+1) leaf a b :=
      ⟨fun x _ => congrFun mem x,keep,base,fun _ => id,reg,tg⟩
    obtain ⟨rest,pos,_⟩ := ih (skip.base.trans (changed.base.trans heap))
      (skip.records.trans (changed.records.trans records)) (skip.tags.trans (changed.tags.trans tags))
    have post := skip.thenMove rest le_rfl
    refine ⟨changed.thenMove post (by omega),?_,?_⟩
    · rw [pos,ptr,inc,records,tags,rowEnd_succ]
    · intro _
      rw [← records]
      exact post.prior.face (by omega) (store.face c heap)

def Schedule : List Row → List Nat → Nat → Prop
  | [],[],_ => True
  | r::rs,c::cs,i =>
    Layout r.setup (.c (atByte (32*c))) (.c (atByte (4*c))) ∧
    Layout (test r.leaf (2*i)) (.reg .x16) (.reg .x17) ∧
    r.leaf = cs.isEmpty ∧ Schedule rs cs (2*i)
  | _,_,_ => False

theorem schedule (h : Height) : Schedule h.rows (capacity h) 1 := by
  cases h <;> repeat' first | refine And.intro rfl ⟨rfl,rfl,?_⟩ | exact True.intro

def Firsts : List Nat → Nat → Word → MachineState → Prop
  | [],_,_,_ => True
  | c::cs,i,a,t => Face i cs.isEmpty a (atByte (32*c)) 0 t ∧
      Firsts cs (2*i) (rowEnd a c i) t

theorem RowsTrace.installed {rs : List Row} {cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (pos : 0 < i) (heap : s.getReg .x13 = 0x101000)
    (id : cs ≠ [] → s.getReg .x14 = 0) :
    Prior i s t ∧ ports t = ports s ∧ Firsts cs i (s.getReg .x9) t := by
  induction trace generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨fun _ _ => rfl,rfl,True.intro⟩
    | cons => exact False.elim valid
  | @cons i s v w t r rs prep walk _ ih =>
    cases cs with
    | nil => exact False.elim valid
    | cons c cs =>
      rw [Schedule] at valid
      obtain ⟨setup,guard,last,valid⟩ := valid
      obtain ⟨mem,keep,ptr,base,owner,b,d⟩ := prep.layout setup
      have head := owner.trans (id (by simp))
      obtain ⟨changed,endAt,face⟩ := walk.installed guard (base.trans heap) b d
      have next : cs ≠ [] → w.getReg .x14 = 0 := by
        intro ne
        have h : r.leaf = false := by rw [last]; cases cs <;> first | contradiction | rfl
        exact (changed.number h).trans head
      obtain ⟨prior,ports',more⟩ := ih valid (by omega) (changed.base.trans (base.trans heap)) next
      have old : Prior i s v := fun x _ => congrFun mem x
      have first := prior.face (show i < 2*i by omega) (face pos)
      rw [ptr,last,head] at first
      rw [endAt,ptr] at more
      exact ⟨(old.trans changed.prior le_rfl).trans prior (by omega),
        ports'.trans (changed.keep.trans keep),first,more⟩

theorem Firsts.keep {cs : List Nat} {a : Word} (f : Firsts cs i a s) (mem : t.mem = s.mem) :
    Firsts cs i a t := by
  induction cs generalizing i a with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [Firsts] at f ⊢
    have old : Prior (i+1) s t := fun x _ => congrFun mem x
    exact ⟨old.face (by omega) f.1,ih f.2⟩

theorem Installed.firsts {h : Height} (initial : Installed h t) :
    ports t = (0,0x2000,64,0x2040) ∧ Firsts (capacity h) 1 0x104000 t := by
  obtain ⟨v,w,trace,a,b,c,p,q,mem⟩ := initial
  obtain ⟨_,preserved,faces⟩ := trace.installed (schedule h) (by decide) b (fun _ => c)
  rw [a] at faces
  exact ⟨q.trans (preserved.trans p),faces.keep mem⟩

end Alias29.U2752.Signer.Scan.Stores.Owner
