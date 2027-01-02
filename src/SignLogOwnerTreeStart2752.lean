import SignLogOwnerRows2752
import SignLogOwnerInstalled2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Inventory headPtr)
set_option autoImplicit false

set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

section
def front (h : Height) := h.seek - 24
def resume (h : Height) := h.seek - 12

private def enter (h : Height) : Result :=
  (symRun {} ((finish h).take 3) (front h) 3).get (by cases h <;> decide +kernel)

private theorem enter_ok (h : Height) :
    symRun {} ((finish h).take 3) (front h) 3 = some (enter h) := (Option.some_get _).symm

private def leave (h : Height) : Result :=
  (symRun {} ((finish h).drop 3) (resume h) 3).get (by cases h <;> decide +kernel)

private theorem leave_ok (h : Height) :
    symRun {} ((finish h).drop 3) (resume h) 3 = some (leave h) := (Option.some_get _).symm

variable {h : Height} {s t : MachineState} {c : Nat → Nat}

private theorem call_layout (inv : Inventory h s c) (root : s.getReg .x6 = 0x101040)
    (same : t.getReg .x6 = s.getReg .x6) (mem : t.mem = s.mem) :
    LogHeads.Layout t (headPtr s 2) (headPtr s 3) := by
  have a := inv.head_layout root
  have eq (p x : Word) : LogHeads.field t p x = LogHeads.field s p x := by
    unfold LogHeads.field
    rw [show t.getMem (p+x) = s.getMem (p+x) from congrFun mem _]
  constructor <;> try simp only [same,eq]
  · exact a.root
  · exact a.child
  · exact a.aligned
  · exact a.first
  · exact a.second
  · exact a.left
  · exact a.right
  · exact a.leftValid
  · exact a.rightValid

theorem finish_run (pc : s.pc = front h) (ctrl : s.getReg .x3 = 0x100000)
    (root : s.getReg .x6 = 0x101040) (inv : Inventory h s c) :
    ∃ t, Steps SignerLog.image s 396 396 t ∧ Seeking h t ∧ t.getReg .x2 = s.getReg .x2 ∧
      ports t = ports s ∧ LogHeads.Cleared (headPtr s 2) (headPtr s 3) 64 s t ∧
      Inventory h t c ∧ Attached.Route.OwnerInputs s t := by
  have start : CodeAt SignerLog.image (front h) ((finish h).take 3) := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have stop : CodeAt SignerLog.image (resume h) ((finish h).drop 3) := by
    cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let u := (enter h).toState s
  have first : Steps SignerLog.image s 3 3 u := by
    cases h
    · exact symRun_sound (enter_ok .four) start s pc True.intro
    · exact symRun_sound (enter_ok .five) start s pc True.intro
    · exact symRun_sound (enter_ok .six) start s pc True.intro
  have keep : u.mem = s.mem := by cases h <;> rfl
  have f : u.getReg .x6 = s.getReg .x6 := by cases h <;> rfl
  have ra : u.getReg .x1 = resume h := by cases h <;> rfl
  have link : u.getReg .x1 &&& ~~~1#64 = resume h := by
    rw [ra]
    cases h <;> decide
  have callpc : u.pc = 0x3be8 := by cases h <;> rfl
  obtain ⟨v,middle,out,regs,flag,back,_⟩ :=
    LogHeads.clear heads_at callpc (call_layout inv root f keep)
  let t := (leave h).toState v
  have last : Steps SignerLog.image v 3 3 t := by
    cases h
    · exact symRun_sound (leave_ok .four) stop v (back.trans link) True.intro
    · exact symRun_sound (leave_ok .five) stop v (back.trans link) True.intro
    · exact symRun_sound (leave_ok .six) stop v (back.trans link) True.intro
  have mem : t.mem = v.mem := by cases h <;> rfl
  have cleared : LogHeads.Cleared (headPtr s 2) (headPtr s 3) 64 s t := by
    exact ⟨fun j hj x e => (congrFun mem x).trans (out.zero j hj x e),
      fun x hx => (congrFun mem x).trans ((out.other x hx).trans (congrFun keep x))⟩
  have same (x : Reg) (hx : x ∈ [.x2,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12]) :
      t.getReg x = u.getReg x := by
    have saved : v.getReg x = u.getReg x := by
      apply regs x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [← saved]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases h <;> rfl
  refine ⟨t,(first.trans middle).trans last,?_,?_,?_,cleared,inv.after_clear cleared⟩
  · refine ⟨?_,(same .x3 (by decide)).trans ?_,(same .x4 (by decide)).trans ?_,
      (same .x6 (by decide)).trans (f.trans root),(same .x7 (by decide)).trans ?_,?_,?_,?_⟩
    all_goals cases h <;> first | rfl | exact ctrl | exact root | exact flag
  · exact (same .x2 (by decide)).trans (by cases h <;> rfl)
  · rw [ports, same .x5 (by decide), same .x10 (by decide), same .x11 (by decide),
      same .x12 (by decide)]
    cases h <;> rfl
end

variable {s t : MachineState} {p : Word} {i : Nat} {h : Height}

private theorem rows_run {rs : List Row} (code : CodeAt SignerLog.image p (rowsCode rs i))
    (valid : rowsValid rs i) (pc : s.pc = p) (c : Cursor i s) (pos : 0 < i) :
    ∃ t, Steps SignerLog.image s (rowsCost rs i) (rowsCost rs i) t ∧
      t.pc = p + offset (rowsCode rs i).length ∧ Fixed s t ∧ RowsTrace rs i s t := by
  induction rs generalizing s p i with
  | nil => exact ⟨_,.refl s,pc.trans (BitVec.add_zero p).symm,.refl _,.nil _ _⟩
  | cons r rs ih =>
    rw [rowsCode] at code
    rw [rowsValid] at valid
    obtain ⟨a,b⟩ := splitCodeOn code
    obtain ⟨u,q,e,d,f,v,setup,trace⟩ := Row.run_trace_on a valid.2.1 pc c pos valid.1
    obtain ⟨v',w,g,k,rest⟩ := ih b valid.2.2 e d (by omega)
    refine ⟨v',q.trans w,?_,f.trans k,.cons setup trace rest⟩
    rw [g,rowsCode,List.length_append,offset_add,BitVec.add_assoc]


private def beginRows : Result := (symRun {} prologue 0x1000 19).get (by decide +kernel)

private theorem begin_ok : symRun {} prologue 0x1000 19 = some beginRows := (Option.some_get _).symm

private theorem outside (s : MachineState) (a : Word) (ha : OutsideTree a) :
    memEval s beginRows.st.mem a = s.getMem a := by
  apply memEval_frame
  intro p hp
  have addresses : beginRows.st.mem.map Prod.fst =
      [⟨none,0x2008⟩,⟨none,0x100010⟩,⟨none,0x100008⟩,⟨none,0x100000⟩] := rfl
  have h := List.mem_map_of_mem (f := Prod.fst) hp
  rw [addresses] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e <;> rw [e]
  · exact ha.1
  all_goals rintro rfl; exact absurd ha.2.1 (by simp only [Addr.eval]; decide)

def Beyond (a : Word) := a.toNat < 0x104000 ∨ 0x800200 ≤ a.toNat

/-- The first two non-root frames are the two head tables cleared at
installation. Their precise limits avoid the HT0 bank, including its
first 512 bytes. See SignLogA5Install2752.md. -/
theorem installedHead (nodes : Nodes (caps h) 1 0x104000 s) (j : Nat) (hj : j < 2) :
    (headPtr s (2+j)).toNat = 0x104000 + j*(72*12250) + 32*12250 := by
  change Nodes (0 :: 12250 :: 2640 :: 1250 :: (capacity h).drop 4) 1 0x104000 s at nodes
  rw [Nodes] at nodes
  have rest := nodes.2
  rw [Nodes] at rest
  have eq := congrArg (BitVec.zeroExtend 64) (rest.1 j hj).limit
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    exact congrArg BitVec.toNat eq

theorem installedSlot (nodes : Nodes (caps h) 1 0x104000 s) (j : Nat) (hj : j < 2)
    (i : Nat) (hi : i < 64) :
    (LogHeads.slot (headPtr s (2+j)) i).toNat < 0x800000 := by
  rw [LogHeads.slot,BitVec.toNat_add,installedHead nodes j hj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega)]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

structure Ready (h : Height) (s t : MachineState) : Prop where
  seek : Seeking h t
  inventory : Inventory h t (fun _ => 0)
  stack : t.getReg .x2 = s.getReg .x2
  packet : ports t = (0,0x2000,64,0x2040)
  link : t.getMem 0x100000 = s.getReg .x1
  position : t.getMem 0x100008 = s.getReg .x11
  posCopy : t.getMem 0x2008 = s.getReg .x11
  frame : ∀ a, OutsideTree a → Beyond a → t.getMem a = s.getMem a
  high : ∀ a : Word, 0x800000 ≤ a.toNat → t.getMem a = s.getMem a
  innerAt : ∀ j, 1 ≤ j → j < h.count → Inner j (Heap.rowModulus (moduli h) 1 j) 0 t
  allocated : ∃ w, Nodes (caps h) 1 0x104000 w ∧ Prior 128 w t ∧
    LogHeads.Cleared (headPtr w 2) (headPtr w 3) 64 w t
  heads : ∃ w, Inventory h w (fun _ => 0) ∧ LogHeads.Cleared (headPtr w 2) (headPtr w 3) 64 w t

theorem install (pc : s.pc = h.entry) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧ Ready h s t := by
  obtain ⟨start,tail⟩ := splitCodeOn (image_at h)
  obtain ⟨bodyCode,_⟩ := splitCodeOn tail
  let v := beginRows.st.toState s (beginRows.pc.eval s + (h.entry - 0x1000#64))
  have r : Steps SignerLog.image s 19 19 v :=
    symRun_reloc begin_ok (by decide) start s pc True.intro
  have vpc : v.pc = h.entry + offset prologue.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,trace⟩ := rows_run bodyCode (valid h) vpc ⟨rfl,rfl⟩ (by decide)
  obtain ⟨inv,_,regs⟩ := inventory (h := h) trace rfl rfl rfl
  have last : w.pc = front h := e.trans (by cases h <;> rfl)
  obtain ⟨t,u,k,b,packet,cleared,next,_⟩ := finish_run last g.ctrl g.root inv
  have keep (x : Word) (hx : Beyond x) : t.getMem x = w.getMem x := by
    have count := Heap.width h
    have size : 1 < h.count := by cases h <;> decide
    apply cleared.other
    intro j hj
    have l := (inv.cells 2 (by decide) (by omega)).slot_range j hj
    have r := (inv.cells 3 (by decide) (by omega)).slot_range j hj
    unfold Beyond at hx
    constructor <;> intro eq <;> rw [eq] at hx <;> omega
  have nodes : Nodes (caps h) 1 0x104000 w :=
    trace.nodes (layout h) (by decide) rfl (fun _ => rfl)
  have high (x : Word) (hx : 0x800000 ≤ x.toNat) : t.getMem x = w.getMem x := by
    apply cleared.other
    intro j hj
    have l : (LogHeads.slot (headPtr w 2) j).toNat < 0x800000 :=
      installedSlot nodes 0 (by decide) j hj
    have r : (LogHeads.slot (headPtr w 3) j).toNat < 0x800000 :=
      installedSlot nodes 1 (by decide) j hj
    constructor <;> intro e <;> rw [e] at hx <;> omega
  have prior : Prior 128 w t := fun x hx => keep x (.inl (by omega))
  have innerAt (j : Nat) (lo : 1 ≤ j) (hi : j < h.count) :
      Inner j (Heap.rowModulus (moduli h) 1 j) 0 t := by
    have size := (Heap.width h).2
    exact prior.innerFields (by omega) (Heap.installed_at trace (layout h) (fields h)
      (checks h) (by decide) rfl (fun _ => rfl) lo hi).2
  rw [unchanged_cost] at q
  have eq : 19 + rowsCost h.rows 1 + 396 = h.cost + 390 := by unfold Height.cost; omega
  refine ⟨t,((r.trans q).trans u).of_eq eq eq,k,next,b.trans g.base,packet.trans regs,?_,?_,?_,?_,
    ?_,innerAt,⟨w,nodes,
      prior,cleared⟩,w,inv,cleared⟩
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · intro a ha hx
    exact (keep a hx).trans ((g.mem a ha.2.2).trans (outside s a ha))

  · intro a ha
    have out : OutsideTree a :=
      ⟨by rintro rfl; exact absurd ha (by decide),.inr (by omega),.inr (by omega)⟩
    exact (high a ha).trans ((g.mem a out.2.2).trans (outside s a out))

theorem installHigh (pc : s.pc = h.entry) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧
      ∀ q : Word, 0x800000 ≤ q.toNat → t.getMem q = s.getMem q := by
  obtain ⟨t,run,ready⟩ := install pc
  exact ⟨t,run,ready.high⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
