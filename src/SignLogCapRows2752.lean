import SignLogCapTermination2752

/-! See docs/reduction/SignLogCapRows2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 12000

variable {im : Image} {h : Hash} {t : MachineState}
    {next final : MachineState → Prop} {b o c d : ℕ}

theorem continueRow (run : FixedSegment im h (fun v => next v ∨ final v) t b o)
    (tail : ∀ v, next v → FixedSegment im h final v c d) :
    FixedSegment im h final t (b+c) (o+d) := by
  refine run.bind ?_
  rintro v (go | stop)
  · exact tail v go
  · exact (FixedSegment.next stop).weaken (Nat.zero_le _) (Nat.zero_le _)

def Rows (im : Image) (h : Hash) (final : MachineState → Prop) (t : MachineState) : Prop :=
  ∃ mid low owner : MachineState → Prop,
    FixedSegment im h (fun v => mid v ∨ final v) t 2100738 718329201 ∧
    (∀ s, mid s → FixedSegment im h (fun v => low v ∨ final v) s 2210764 695328043) ∧
    (∀ s, low s → FixedSegment im h (fun v => owner v ∨ final v) s 1866859 671974160) ∧
    (∀ s, owner s → FixedSegment im h final s 2746229 688266438)

theorem Rows.exact_cost (rows : Rows im h final t) :
    FixedSegment im h final t 8924590 2773897842 := by
  obtain ⟨mid,low,owner,a,b,c,d⟩ := rows
  exact continueRow a fun s hs =>
    continueRow (b s hs) fun u hu => continueRow (c u hu) d

theorem Rows.paid (rows : Rows im h final t) :
    FixedSegment im h final t 9000000 2830000000 :=
  rows.exact_cost.weaken (by decide) (by decide)

theorem local_of_rows {s : Submission} {x : Input s.sizes .sign} {ready pay : Index}
    (entry : FixedSegment (s.image .sign) h (ready 0 0) (initialState s .sign x)
      609052 4289040586)
    (active : ∀ i j t, ready i j t → Active i j)
    (paying : ∀ i j t, pay i j t → Active i j)
    (scan : ∀ i j t, ready i j t → FixedSegment (s.image .sign) h
      (fun u => Cut ready (i+1) j u ∨ pay i j u) t 1 425)
    (rows : ∀ i j t, pay i j t → Rows (s.image .sign) h (Cut ready (i+1) (j+1)) t)
    (reject : ∀ t : MachineState, t.pc = 0x136c → FixedSegment (s.image .sign) h Done t 0 3) :
    Local s h x :=
  ⟨ready,pay,entry.weaken (by decide) (by decide),active,paying,
    fun i j t ht => (scan i j t ht).weaken le_rfl (by decide),
    fun i j t ht => (rows i j t ht).paid,reject⟩

#print axioms continueRow
#print axioms Rows.exact_cost
#print axioms Rows.paid
#print axioms local_of_rows
end Alias29.U2752.LogCap
