import HT3Marks2752

/-! From the PRF answer words to the exact coefficient table and
the final quotient remaining in the division buffer. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits limbs prologue)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t : MachineState} {g j X : Nat} {h : Hash} {seed : BitVec 128}
  {as : List (BitVec 256)}

def number (h : Hash) (seed : BitVec 128) (g : Nat) : Nat :=
  joinAns (evalWithAnswerFn h (TreeLeaf.queries seed g))

theorem ideal (h : Hash) (seed : BitVec 128) (g : Nat) :
    evalWithAnswerFn h (coefsM seed 3 0 g) = coefsOf (digits g) (number h seed g) := by
  rw [coefsM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

structure Table (s : MachineState) (g X : Nat) : Prop where
  tree : s.getMem 0x2008 = 0
  coeff : LeafPoly.Coefficients s (digits g) X

private theorem answer_words {pc : Word} (q : TreeLeaf.Coefficients pc s g as) :
    LeafPoly.Answers s as := by
  intro i hi
  exact q.data i (q.length ▸ hi)

theorem answers (q : TreeLeaf.Coefficients (prologue .sign) s g as) :
    LeafPoly.Answers s as := answer_words q

/-- Each pass emits one remainder to the three-word coefficient slots
at 0x5000 and replaces the dividend at 0x4000 with its quotient. -/
theorem converted_for {m : Mode} (q : TreeLeaf.Coefficients (prologue m) s g as)
    (c : LeafAll.Converted m s t g) :
    Table t g (joinAns as) ∧
    LeafPoly.Input t.mem (limbs g) (joinAns as / P_F ^ digits g) := by
  have count : as.length ≤ 13 := by rw [q.length]; unfold TreeLeaf.calls TreeLeaf.size; omega
  have len : 8 * as.length = limbs g := by rw [q.length]; rfl
  have fit : joinAns as < 2^(32*limbs g) := by
    rw [← len,show 32*(8*as.length) = 64*(4*as.length) by omega]
    exact joinAns_lt as
  have input := (answer_words q).input count
  rw [len] at input
  obtain ⟨_,coeff,rem⟩ := LeafPoly.convert_exact (i := 0) (digits g) (by omega)
    fit (by rw [Nat.zero_add]; exact (LeafAll.digit_range g).2) input
  refine ⟨⟨(c.frame 0x2008 (by
    unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; decide)).trans q.tree,?_⟩,?_⟩
  · intro i hi
    change LeafPoly.read t.mem i = _
    rw [c.words]
    simpa only [Nat.zero_add] using coeff i hi
  · rw [c.words]
    exact rem

theorem converted (q : TreeLeaf.Coefficients (prologue .sign) s g as)
    (c : LeafAll.Converted .sign s t g) :
    Table t g (joinAns as) ∧
    LeafPoly.Input t.mem (limbs g) (joinAns as / P_F ^ digits g) := converted_for q c

/-- The observed PRF and the image's quotient conversion, ending at
the first leaf of the group with the ideal coefficient digits. -/
theorem setup (entry : TreeLeaf.Ready (prologue .sign) s g) (hg : g < 35)
    (key : TreeLeaf.Seed s seed) (h : Hash) :
    let c := LeafAll.throughCost g
    ∃ t, Runs .sign h s t c.steps c.cycles c.blocks ∧ LeafAll.Entry .sign t g 0 ∧
      Table t g (number h seed g) ∧
      LeafPoly.Input t.mem (limbs g) (number h seed g / P_F ^ digits g) := by
  obtain ⟨u,path,q,_⟩ := TreeLeaf.run_group_fixed (LeafAll.prf_at .sign) entry hg key h
  obtain ⟨t,steps,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q)
  have pre : Runs .sign h s u (TreeLeaf.groupCost g).steps (TreeLeaf.groupCost g).cycles
      (TreeLeaf.groupCost g).blocks := path
  exact ⟨t,LeafAll.join pre (LeafAll.steps steps),c.first,converted q c⟩

/-- A leaf frame suffices to reuse the exact table in either image. -/
theorem Table.preserve {m : Mode} {f : Nat} (table : Table s g X)
    (kept : ∀ p, LeafAll.OutsideLeaf m f p → t.getMem p = s.getMem p) :
    Table t g X := by
  refine ⟨(kept 0x2008 ?_).trans table.tree,?_⟩
  · refine ⟨?_,.inl ?_⟩
    · unfold LeafAll.OutsideLoop Outside; cases m <;> decide
    · change 0x2008 < 0x80000 + 72*f
      omega
  have frame (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x6000) :
      t.getMem p = s.getMem p :=
    kept p ⟨⟨⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩,
      .inl hi⟩,.inl (by omega)⟩
  intro i hi
  have := (LeafAll.digit_range g).2
  obtain ⟨c0,c1,c2⟩ := LeafPoly.coeff_offsets (i := i) (by omega)
  rw [← table.coeff i hi,LeafPoly.words,LeafPoly.words,frame,frame,frame] <;> omega

theorem Table.follow {m : Mode} (table : Table s g X) (q : LeafAll.Outcome m h s t g j) :
    Table t g X := table.preserve q.frame

theorem Table.next (table : Table s g X) (q : LeafAll.Outcome .sign h s t g j) :
    Table t g X := table.follow q

#print axioms converted_for
#print axioms Table.preserve
#print axioms Table.follow
#print axioms ideal
#print axioms converted
#print axioms setup
#print axioms Table.next
end Alias29.U2752.Signer.HT3Coeff
