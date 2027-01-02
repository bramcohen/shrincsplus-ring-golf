import SignLogOwnerTreeStart2752
import SignLogCapChildHeaderRows2752
import SignLogStoreSite2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case".
The private row induction from SignLogOwnerTreeStart2752 is repeated
to retain RowsTrace. Steps.det identifies its exit with install. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Readback
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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

def beginRows : Result := (symRun {} prologue 0x1000 19).get (by decide +kernel)

private theorem begin_ok : symRun {} prologue 0x1000 19 = some beginRows := (Option.some_get _).symm

theorem install_replay (pc : s.pc = h.entry)
    (exitRun : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) :
    ∃ w, Fixed s w ∧
      RowsTrace h.rows 1 (beginRows.st.toState s (beginRows.pc.eval s + (h.entry - 0x1000#64))) w ∧
      (∀ x : Word, Beyond x → t.getMem x = w.getMem x) := by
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
  subst same
  exact ⟨w,g,trace,keep⟩

theorem headerAt (pc : s.pc = h.entry) (exitRun : Steps SignerLog.image s (h.cost+390) (h.cost+390) t)
    {j d : Nat} (height : d < h.value.toNat) (first : 2^d ≤ j) (last : j < 2*2^d) :
    t.getMem (framePtr j+32) = Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.joinHeader h.value.toNat d j := by
  obtain ⟨w,_,trace,keep⟩ := install_replay pc exitRun
  have prior : Prior 128 w t := fun x hx => keep x (.inl (by omega))
  have bound := (Heap.width h).2
  unfold Height.count at bound
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) height.le
  exact (prior.headerWord (by omega)).trans
    (trace.header (layout h) (headerChecks h) rfl (by decide) rfl (fun _ => rfl)
      (Nat.zero_le _) height first last)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Readback
