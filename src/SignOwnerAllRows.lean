import SignOwnerInnerRows

/-! Recover every node in every heap row from the concrete allocation
trace. The owner counter advances only on the leaf row, whereas every
node advances the storage cursor by 72 bytes per reserved record. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {i j n m cap : Nat} {leaf : Bool} {a b o : Word}

structure Node (i : Nat) (leaf : Bool) (a b o : Word) (s : MachineState) : Prop
    extends Face i leaf a b o s where
  link : Linked i s

theorem Prior.node (g : Prior j s t) (lt : i < j)
    (f : Node i leaf a b o s) : Node i leaf a b o t := by
  have prior : Prior (i+1) s t := fun x hx => g x (by omega)
  exact ⟨g.face lt f.toFace,prior.linked f.link⟩

theorem Effect.node (store : Effect (body leaf) s t) (c : Cursor i s)
    (heap : s.getReg .x13 = 0x101000) :
    Node i leaf (s.getReg .x9) (s.getReg .x16) (s.getReg .x14) t := by
  refine ⟨store.face c heap,?_⟩
  cases leaf
  · exact (store.innerFields (m := (s.getReg .x15).toNat) (d := 0) c heap
      (by simp [atByte]) (by simp)).link
  · exact (store.linked c heap).1

def counter (leaf : Bool) (x : Word) (j : Nat) := if leaf then x + atByte j else x

theorem RowTrace.node (walk : RowTrace leaf n i m s t)
    (valid : Layout (test leaf n) (.reg .x16) (.reg .x17))
    (heap : s.getReg .x13 = 0x101000) (records : s.getReg .x16 = atByte (32*cap))
    (tags : s.getReg .x17 = atByte (4*cap)) (lt : j < m) :
    Node (i+j) leaf (rowEnd (s.getReg .x9) cap j) (atByte (32*cap))
      (counter leaf (s.getReg .x14) j) t := by
  induction walk generalizing j with
  | nil => omega
  | @cons i m s a b t c bound store check rest ih =>
    obtain ⟨changed,inc⟩ := store.move c bound
    obtain ⟨mem,_,ptr,base,id,reg,tg⟩ := check.layout valid
    have h := base.trans (changed.base.trans heap)
    have r := reg.trans (changed.records.trans records)
    have d := tg.trans (changed.tags.trans tags)
    cases j with
    | zero =>
      have later := (rest.installed valid h r d).1
      have keep : Prior (i+1) a b := fun x _ => congrFun mem x
      have head := (keep.trans later.prior le_rfl).node (by omega) (store.node c heap)
      have ctr : counter leaf (s.getReg .x14) 0 = s.getReg .x14 := by
        cases leaf
        · rfl
        · exact BitVec.add_zero _
      rw [rowEnd,Nat.zero_mul,show atByte 0 = 0#64 from rfl,BitVec.add_zero,← records,ctr]
      exact head
    | succ j =>
      have tail := ih h r d (show j < m by omega)
      have ctr : counter leaf (b.getReg .x14) j = counter leaf (s.getReg .x14) (j+1) := by
        rw [id]
        cases leaf
        · exact changed.number rfl
        · rw [(store.linked c heap).2]
          change s.getReg .x14 + 1 + atByte j = s.getReg .x14 + atByte (j+1)
          rw [BitVec.add_assoc,BitVec.add_comm 1,atByte,atByte,BitVec.ofNat_add]; rfl
      rw [ptr,inc,records,tags,rowEnd_succ,ctr,show i+1+j = i+(j+1) by omega] at tail
      exact tail

def Nodes : List Nat → Nat → Word → MachineState → Prop
  | [],_,_,_ => True
  | c::cs,i,a,t =>
    (∀ j < i, Node (i+j) cs.isEmpty (rowEnd a c j) (atByte (32*c)) (counter cs.isEmpty 0 j) t) ∧
    Nodes cs (2*i) (rowEnd a c i) t

theorem RowsTrace.nodes {rs : List Row} {cs : List Nat} (trace : RowsTrace rs i s t)
    (valid : Schedule rs cs i) (pos : 0 < i) (heap : s.getReg .x13 = 0x101000)
    (id : cs ≠ [] → s.getReg .x14 = 0) : Nodes cs i (s.getReg .x9) t := by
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
      have head := owner.trans (id (by simp))
      obtain ⟨changed,endAt,_⟩ := walk.installed guard (base.trans heap) b d
      have next : cs ≠ [] → w.getReg .x14 = 0 := by
        intro ne
        have h : r.leaf = false := by rw [last]; cases cs <;> first | contradiction | rfl
        exact (changed.number h).trans head
      have k := changed.base.trans (base.trans heap)
      have prior := (rest.installed valid (by omega) k next).1
      have more := ih valid (by omega) k next
      rw [endAt,ptr] at more
      refine ⟨?_,more⟩
      intro j lt
      have node := walk.node guard (base.trans heap) b d lt
      rw [ptr,last,head] at node
      exact prior.node (by omega) node

theorem Nodes.keep {cs : List Nat} (f : Nodes cs i a s) (mem : t.mem = s.mem) :
    Nodes cs i a t := by
  induction cs generalizing i a with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [Nodes] at f ⊢
    have prior : Prior (2*i) s t := fun x _ => congrFun mem x
    exact ⟨fun j hj => prior.node (by omega) (f.1 j hj),ih f.2⟩

theorem Installed.nodes {h : Height} (e : Installed h t) :
    Nodes (capacity h) 1 0x104000 t := by
  obtain ⟨v,w,trace,a,b,c,_,_,mem⟩ := e
  have nodes := trace.nodes (schedule h) (by decide) b (fun _ => c)
  rw [a] at nodes
  exact nodes.keep mem

end Alias29.U2752.Signer.Scan.Stores.Owner
