import SignLogCapChildChoiceHeads2752
import SignLogCapChildEmptyBanks2752
import SignLogOwnerTreeStart2752
import SignLogCapOwnerStart2752
import SignLogOwnerGate2752
import SignLogStoreSite2752

/-! See docs/reduction/SignLogCapChildChoices2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.ChoiceKeep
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

theorem installedAbove (pc : s.pc = h.entry)
    (exitRun : Steps SignerLog.image s (h.cost+390) (h.cost+390) t)
    (ready : Ready h s t) : Above s t := by
  obtain ⟨start,tail⟩ := splitCodeOn (image_at h)
  obtain ⟨bodyCode,_⟩ := splitCodeOn tail
  let v := beginRows.st.toState s (beginRows.pc.eval s + (h.entry - 0x1000#64))
  have r : Steps SignerLog.image s 19 19 v :=
    symRun_reloc begin_ok (by decide) start s pc True.intro
  have vpc : v.pc = h.entry + offset prologue.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,trace⟩ := rows_run bodyCode (valid h) vpc ⟨rfl,rfl⟩ (by decide)
  obtain ⟨inv,_,regs⟩ := inventory (h := h) trace rfl rfl rfl
  have finalPC : w.pc = front h := e.trans (by cases h <;> rfl)
  obtain ⟨z,u,_,_,_,cleared,_,_⟩ := finish_run finalPC g.ctrl g.root inv
  have keep (x : Word) (hx : Beyond x) : z.getMem x = w.getMem x := by
    have count := Heap.width h
    have size : 1 < h.count := by cases h <;> decide
    apply cleared.other
    intro j hj
    have l := (inv.cells 2 (by decide) (by omega)).slot_range j hj
    have r := (inv.cells 3 (by decide) (by omega)).slot_range j hj
    unfold Beyond at hx
    constructor <;> intro eq <;> rw [eq] at hx <;> omega

  rw [unchanged_cost] at q
  have eq : 19 + rowsCost h.rows 1 + 396 = h.cost + 390 := by unfold Height.cost; omega
  have same := Steps.det exitRun (((r.trans q).trans u).of_eq eq eq)

  subst z
  have prior : Prior 128 w t := fun x hx => keep x (.inl (by omega))
  have high := aboveClear ready prior cleared
  intro x hx
  have out : OutsideTree x := ⟨by rintro rfl; exact absurd hx (by decide),by omega,by omega⟩
  exact (high x hx).trans ((g.mem x out.2.2).trans (outside s x out))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.ChoiceKeep
