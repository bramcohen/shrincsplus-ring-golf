import HT3LaunchLazyJoin2752

/-! Read back the first pair header after the frame 513 END write and the
frame 256 cursor write. It lies just beyond the range saved by PairKept. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState}
  {seed : BitVec 128} {ra sp : Word}

private theorem label_zero {x : BitVec 32} (zero : x.toNat = 0) : x.zeroExtend 64 = 0 := by
  have eq : x = 0 := BitVec.eq_of_toNat_eq zero
  rw [eq]
  rfl

/-- The first pair keeps all but the packet, the new right record,
frame 513 END and frame 256 cursor. -/
theorem Loaded.first_table_frame (r : Loaded m h seed ra sp s) :
    ∃ w, Runs m h s w 115 262 1 ∧ FirstPair m s w ∧
      TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ TopHash.header w = 0x3200 ∧
      ∀ q : Word, q ≠ addr 513 → q ≠ addr 256 + 24 →
        (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) →
        (q.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ q.toNat) → w.getMem q = s.getMem q := by
  obtain ⟨u,path,e,t,_,tip,_,_,parsed,_,entry⟩ := r.right_entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rec₁,par⟩ := r.trace
  have mode : u.getReg .x7 = 0 := (entry.kept _ (by decide)).trans
    ((parsed.regs _ (by decide)).trans ((tip.kept.regs _ (by decide)).trans par.mode))
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have layout : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,run,out⟩ := empty_twins layout twins e.pc mode
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have keep (p : Word) (ne : p ≠ addr 513) : x.getMem p = u.getMem p := by
    refine (rest p (by rw [e.frame]; exact ne)).trans ?_
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  have back (p : Word) (ne : p ≠ addr 513)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) :
      x.getMem p = s.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have sib : x.getReg .x4 ^^^ 64 = addr 512 := by rw [node]; rfl
  have draw : ReturningRight m x (addr 256) 0x4bbb50 0x4bbcb8 := by
    refine ⟨here,(out.regs _ (by decide)).trans mode,?_,?_,?_,?_,?_,
      by rw [node]; unfold Span; decide,by rw [sib]; unfold Span; decide,
      by unfold Span; decide,by unfold Span; decide,by unfold Span; decide⟩
    · rw [field,node,word,back _ (by decide) (by decide) (by decide)]
      have q := tip.parent
      rw [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
      exact q
    · rw [word,back _ (by decide) (by decide) (by decide)]
      exact par.step
    · rw [sib,word,back _ (by decide) (by decide) (by decide)]
      exact par.start
    · have old := out.start
      rw [e.frame] at old
      rw [node,← first_eq,TopSeek.first,old,e.keep _ (by decide) (by decide)]
      have q := tip.start
      rw [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
      exact q
    · apply Eq.trans (b := 0)
      · rw [label,word,keep _ (by decide)]
        exact label_zero e.label
      · rw [label,word,back _ (by decide) (by decide) (by decide),par.keep _ (by decide) (by decide)]
        exact (label_zero rec₁.label).symm
  obtain ⟨w,cmp,b⟩ := draw.pair
  have pair : FirstPair m s w := by
    refine ⟨b.pc,b.frame,b.mode,b.left,b.right,b.cursor,?_⟩
    intro p hp
    refine (b.keep _ ?_).trans (back p ?_ (by omega) (.inr hp)) <;>
      rintro rfl <;> exact absurd hp (by decide)
  have safe : PairKept s w := by
    constructor
    · intro reg hr
      simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact (b.regs _ (by decide)).trans ((out.regs _ (by decide)).trans
          ((entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (tip.kept.regs _ (by decide)))))
    · intro p lo hi
      refine (b.keep _ ?_).trans (back p ?_ (by omega) (.inl (by omega))) <;>
        rintro rfl <;> exact absurd hi (by decide)
  have header : TopHash.header w = 0x3200 := by
    obtain ⟨_,_,heap,mem⟩ := rec₁.snapshot.init
    rw [TopHash.header,b.frame,b.keep _ (by decide),back _ (by decide) (by decide) (by decide),
      par.keep _ (by decide) (by decide),mem _ (by decide) (by decide)]
    exact (heap.readback 256 (by decide) (by decide)).header
  obtain ⟨ready,table,_⟩ := pair.ready r safe
  refine ⟨w,LeafAll.join path (LeafAll.steps (run.trans cmp)),pair,ready,table,header,?_⟩
  intro q right cursor away far
  exact (b.keep _ cursor).trans ((keep q right).trans (e.keep q away far))

/-- The first pair handler starts after 24 + 62 + 4 + 25 instructions. -/
theorem Loaded.first_table_header (r : Loaded m h seed ra sp s) :
    ∃ w, Runs m h s w 115 262 1 ∧ FirstPair m s w ∧
      TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ TopHash.header w = 0x3200 := by
  obtain ⟨w,run,pair,ready,table,header,_⟩ := r.first_table_frame
  exact ⟨w,run,pair,ready,table,header⟩

/-- The body of FirstHeader from Uniform2754StatusCleanFirst. -/
theorem Loaded.first_header (r : Loaded m h seed ra sp s) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w ∧
      TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.header w).toNat % 4096 = 512 := by
  obtain ⟨w,run,pair,ready,table,header⟩ := r.first_table_header
  exact ⟨w,10,run,by decide,pair,ready,table,by rw [header]; decide⟩

#print axioms Loaded.first_table_frame
#print axioms Loaded.first_table_header
#print axioms Loaded.first_header
end Alias29.U2752.HT3.Launch
