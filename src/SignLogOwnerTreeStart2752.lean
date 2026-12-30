import SignLogOwnerInstalled2752
import SignLogOwnerTurn2752

/-! Execute the capped allocation trace and the shared owner clear.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Inventory headPtr)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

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

structure Ready (h : Height) (s t : MachineState) : Prop where
  seek : Seeking h t
  inventory : Inventory h t (fun _ => 0)
  stack : t.getReg .x2 = s.getReg .x2
  packet : ports t = (0,0x2000,64,0x2040)
  link : t.getMem 0x100000 = s.getReg .x1
  position : t.getMem 0x100008 = s.getReg .x11
  posCopy : t.getMem 0x2008 = s.getReg .x11
  frame : ∀ a, OutsideTree a → Beyond a → t.getMem a = s.getMem a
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
  have prior : Prior 128 w t := fun x hx => keep x (.inl (by omega))
  have innerAt (j : Nat) (lo : 1 ≤ j) (hi : j < h.count) :
      Inner j (Heap.rowModulus (moduli h) 1 j) 0 t := by
    have size := (Heap.width h).2
    exact prior.innerFields (by omega) (Heap.installed_at trace (layout h) (fields h)
      (checks h) (by decide) rfl (fun _ => rfl) lo hi).2
  rw [unchanged_cost] at q
  have eq : 19 + rowsCost h.rows 1 + 396 = h.cost + 390 := by unfold Height.cost; omega
  refine ⟨t,((r.trans q).trans u).of_eq eq eq,k,next,b.trans g.base,packet.trans regs,?_,?_,?_,?_,
    innerAt,⟨w,trace.nodes (layout h) (by decide) rfl (fun _ => rfl),
      prior,cleared⟩,w,inv,cleared⟩
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · exact (keep _ (by unfold Beyond; decide)).trans ((g.mem _ (by decide)).trans rfl)
  · intro a ha hx
    exact (keep a hx).trans ((g.mem a ha.2.2).trans (outside s a ha))

#print axioms rows_run
#print axioms begin_ok
#print axioms outside
#print axioms install
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
