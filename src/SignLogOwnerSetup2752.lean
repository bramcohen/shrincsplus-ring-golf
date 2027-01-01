import SignLogOwnerInstalled2752
import SignLogOwnerTurn2752
import SignLogAppend2752
import WordMem

/-! The capped signer calls the shared head clear after allocating the
owner rows. Keep the allocation trace as well as the resulting seek state. -/

namespace Alias29.U2752.SignerLog.OwnerSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Heap (headPtr)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

theorem costs : (Height.four.cost+390,Height.five.cost+390,Height.six.cost+390) =
    (1192,1966,3509) := by decide

variable {s t : MachineState} {h : Height}

private def past : List Nat → Nat → Word → Word
  | [],_,a => a
  | d::ds,i,a => past ds (2*i) (rowEnd a d i)

-- Run each row and account for its allocation cursor before x9 is reused.
private theorem allocate {p : Word} {rs : List Row} {cs : List Nat} {i : Nat}
    (code : CodeAt image p (rowsCode rs i)) (valid : rowsValid rs i)
    (layout : Schedule rs cs i) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i)
    (heap : s.getReg .x13 = 0x101000) :
    ∃ t, Steps image s (rowsCost rs i) (rowsCost rs i) t ∧
      t.pc = p + offset (rowsCode rs i).length ∧ Fixed s t ∧
      RowsTrace rs i s t ∧ t.getReg .x9 = past cs i (s.getReg .x9) := by
  induction rs generalizing s p i cs with
  | nil =>
    cases cs with
    | nil => exact ⟨_,.refl s,pc.trans (BitVec.add_zero p).symm,.refl _,.nil _ _,rfl⟩
    | cons => exact False.elim layout
  | cons r rs ih =>
    cases cs with
    | nil => exact False.elim layout
    | cons d ds =>
      rw [rowsCode] at code
      rw [rowsValid] at valid
      rw [Schedule] at layout
      obtain ⟨a,b⟩ := splitCodeOn code
      obtain ⟨u,q,e,f,k,_,prep,walk⟩ := Row.run_trace_on a valid.2.1 pc c pos valid.1
      obtain ⟨_,_,ptr,base,_,records,tags⟩ := prep.layout layout.1
      obtain ⟨move,next,_⟩ := walk.installed layout.2.1 (base.trans heap) records tags
      obtain ⟨w,out,last,keep,rest,endAt⟩ :=
        ih b valid.2.2 layout.2.2.2 e f (by omega) (move.base.trans (base.trans heap))
      refine ⟨w,q.trans out,?_,k.trans keep,.cons prep walk rest,?_⟩
      · rw [last,rowsCode,List.length_append,offset_add,BitVec.add_assoc]
      · rw [endAt,next,ptr,past]

def arenaEnd : Height → Word
  | .four => 0x4c9520
  | .five => 0x4e3c20
  | .six => 0x562520

/-- The first pair of nonroot frames reserve 12,250 record slots each.
The clear starts at the two record limits. -/
private theorem limits {cs : List Nat} (n : Nodes (0::12250::cs) 1 0x104000 s) :
    headPtr s 2 = 0x163b40 ∧ headPtr s 3 = 0x23b090 := by
  rw [Nodes,Nodes] at n
  exact ⟨congrArg (BitVec.zeroExtend 64) (n.2.1 0 (by decide)).limit,
    congrArg (BitVec.zeroExtend 64) (n.2.1 1 (by decide)).limit⟩

shrincs_block beginSetup := symRun {} LogRows.prologue 0x1000#64 19

structure Built (h : Height) (s t : MachineState) : Prop where
  seek : Seeking h t
  rowsDone : ∃ v w, RowsTrace (LogRows.rows h) 1 v w ∧
    v.getReg .x9 = 0x104000 ∧ v.getReg .x13 = 0x101000 ∧ v.getReg .x14 = 0 ∧
    ports v = (0,0x2000,64,0x2040) ∧ ports t = ports w ∧ Prior 128 w t ∧
    Steps image s (19+rowsCost h.rows 1) (19+rowsCost h.rows 1) w ∧
    Steps image w 396 396 t ∧ w.getReg .x9 = arenaEnd h ∧
    (w.getReg .x9).toNat < 0x800000 ∧
    (∀ a, OutsideTree a → w.getMem a = s.getMem a) ∧
    LogHeads.Cleared 0x163b40 0x23b090 64 w t
  inventory : Heap.Inventory h t (fun _ => 0)
  base : t.getReg .x2 = s.getReg .x2
  link : t.getMem 0x100000 = s.getReg .x1
  position : t.getMem 0x100008 = s.getReg .x11
  counter : t.getMem 0x100010 = replaceWord32 (s.getMem 0x100010) 0 1150000
  packet : t.getMem 0x2008 = s.getReg .x11

theorem run (pc : s.pc = h.entry) :
    ∃ t, Steps image s (h.cost+390) (h.cost+390) t ∧ Built h s t := by
  obtain ⟨entry,tail⟩ := splitCodeOn (LogRows.image_at h)
  obtain ⟨bodyCode,_⟩ := splitCodeOn tail
  have r := symRun_reloc beginSetup (by decide) entry s pc True.intro
  let v := beginSetup.res.st.toState s (beginSetup.res.pc.eval s + (h.entry - 0x1000#64))
  have vpc : v.pc = h.entry + offset LogRows.prologue.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,trace,ptr⟩ :=
    allocate bodyCode (LogRows.valid h) (LogRows.layout h) vpc ⟨rfl,rfl⟩ (by decide) rfl
  obtain ⟨inv,_,_⟩ := LogRows.inventory (h := h) trace rfl rfl rfl
  have last : w.pc = LogRows.front h := e.trans (by cases h <;> rfl)
  obtain ⟨t,u,k,b,packet,cleared,next,_⟩ := LogRows.finish_run last g.ctrl g.root inv
  have prior : Prior 128 w t := by
    intro a ha
    have size : 1 < h.count := by cases h <;> decide
    apply cleared.other
    intro j hj
    have l := (inv.cells 2 (by decide) (by omega)).slot_range j hj
    have r := (inv.cells 3 (by decide) (by omega)).slot_range j hj
    constructor <;> intro eq <;> rw [eq] at ha <;> omega
  have nodes : Nodes (LogRows.caps h) 1 0x104000 w :=
    trace.nodes (LogRows.layout h) (by decide) rfl (fun _ => rfl)
  obtain ⟨left,right⟩ := limits nodes
  rw [left,right] at cleared
  rw [show v.getReg .x9 = 0x104000 from rfl] at ptr
  have endAt : w.getReg .x9 = arenaEnd h := ptr.trans (by cases h <;> decide)
  rw [LogRows.unchanged_cost] at q
  have eq : 19 + rowsCost h.rows 1 + 396 = h.cost + 390 := by unfold Height.cost; omega
  refine ⟨t,((r.trans q).trans u).of_eq eq eq,k,
    ⟨v,w,trace,rfl,rfl,rfl,rfl,packet,prior,r.trans q,u,endAt,?_,?_,cleared⟩,
    next,b.trans g.base,?_,?_,?_,?_⟩
  · rw [endAt]; cases h <;> decide
  · intro a ha
    refine (g.mem a ha.2.2).trans ?_
    apply memEval_frame
    simp only [beginSetup.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval]
    · exact ha.1
    all_goals rintro rfl; exact absurd ha.2.1 (by decide)
  all_goals exact (prior _ (by decide)).trans ((g.mem _ (by decide)).trans rfl)

/-- Read the arena end on the row trace itself, before the shared head
clear reuses x9. The postcondition records all writes by the finish. -/
theorem Built.arena (b : Built h s t) :
    ∃ w, Steps image s (19+rowsCost h.rows 1) (19+rowsCost h.rows 1) w ∧
    Steps image w 396 396 t ∧ w.getReg .x9 = arenaEnd h ∧
    (w.getReg .x9).toNat < 0x800000 ∧
    (∀ a, OutsideTree a → w.getMem a = s.getMem a) ∧
    LogHeads.Cleared 0x163b40 0x23b090 64 w t := by
  obtain ⟨_,w,_,_,_,_,_,_,_,out⟩ := b.rowsDone
  exact ⟨w,out⟩

theorem Built.keep (b : Built h s t) (a : Word) (outside : OutsideTree a)
    (other : ∀ j, j < 64 → a ≠ LogHeads.slot 0x163b40 j ∧ a ≠ LogHeads.slot 0x23b090 j) :
    t.getMem a = s.getMem a := by
  obtain ⟨_,_,_,_,_,frame,cleared⟩ := b.arena
  exact (cleared.other a other).trans (frame a outside)

theorem Built.frame (b : Built h s t) (a : Word) (outside : OutsideTree a)
    (beyond : a.toNat < 0x104000 ∨ 0x800000 ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply b.keep a outside
  intro j hj
  constructor <;> intro e <;> rw [e] at beyond <;>
    simp only [LogHeads.slot,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (0x163b40 : Word).toNat = 0x163b40 from rfl,
      show (0x23b090 : Word).toNat = 0x23b090 from rfl] at beyond <;> omega

theorem Built.credits (b : Built h s t) :
    t.getWord32 0x100010 = 1150000 ∧ t.getWord32 0x100014 = s.getWord32 0x100014 := by
  change extractWord32 (t.getMem 0x100010) 0 = _ ∧
    extractWord32 (t.getMem 0x100010) 1 = extractWord32 (s.getMem 0x100010) 1
  rw [b.counter]
  exact ⟨(WordMem.extractWord32_replaceWord32_same _ _).1,
    (WordMem.extractWord32_replaceWord32_other _ _).1⟩

theorem Built.log (b : Built h s t) {fs : History Place} (inv : Keys.LogInv fs s) :
    Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  have val : (BitVec.ofNat 64 (0x58200 + 8*i)).toNat = 0x58200 + 8*i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine b.frame _ ?_ (.inl (by omega))
  unfold OutsideTree
  rw [val]
  refine ⟨?_,by omega⟩
  intro eq
  rw [eq,show (0x2008 : Word).toNat = 0x2008 from rfl] at val
  omega

#print axioms costs
#print axioms allocate
#print axioms run
#print axioms Built.arena
#print axioms Built.keep
#print axioms Built.credits
#print axioms Built.log
end Alias29.U2752.SignerLog.OwnerSetup
