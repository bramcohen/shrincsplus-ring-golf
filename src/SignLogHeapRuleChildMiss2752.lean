import SignLogMatchedRoot2752
import SignLogHeapRuleMatchRun2752

/-!
Phase rule 5 at a root child, the helper's miss exit (cost plan H7c, depth one, gap (b)).

At a root child the indexed append helper walks the bucket of the reply's label. When the bucket
holds a record whose two limbs equal the reply's, or 256 records, the helper does not link the new
slot. It returns to `LogHeads.missPC l` (`appendPC + 628`, the same word the Full arm of the seek
dispatch reaches). The new record has been written at the slot, but END was not advanced, so the
machine still shows the heap it started from.

* `Matched.root_miss` (machine): from the matched word, at most `2616` steps with the one pair call
  to a state at `LogHeads.missPC l` that keeps the registers `Logical.kept`, the tree word, and
  every memory word at or above 0x2060 outside the new slot.
* `Logical.MatchAt.realizes_keep`: such a state still realizes the heap `H` of `MatchAt`.
* `Logical.MatchAt.run_miss`: from `MatchAt` at a root child, one run with the single call
  `pairQuery l I H li ri` and at most `2616` steps reaches `LogHeads.missPC l` realizing `H`
  (the shape of the Full case of `SeekEnd`).

Hypotheses of `run_miss` beyond `MatchAt` and `a = 2 ∨ a = 3`: `dup`, the label bucket of the reply
holds 256 or more records, or a record with both limbs equal to the reply's. This is the negation of
the `few ∧ fresh` pair of `MatchAt.run_root` (`SignLogHeapRuleChildRun2752`), so the two rules
together cover every root-child match. Jointly satisfiable: a root child whose bucket already holds
an earlier record with the reply's limbs. `root_miss` takes the machine hypotheses of
`Matched.root_new` with `dup` in place of `nodes`, `few` and `dsep`.
-/

namespace Alias29.U2752.SignerLog.Scan.PathWindow.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open LogHeads (Agree appending appendPC tagPC)
open Uniform2752.JoinLabel (Fits divisor)

variable {l : Layer} {s : MachineState} {n m : Nat}

/-- The matched pair at a root child when the helper misses: pair call, reply, store head,
helper call, bucket walk, return to the miss word. END is not advanced. -/
theorem root_miss_paid (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (near : TopHash.parent s = s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    {xs : List Word} {d : Word}
    (chain : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m))) xs d)
    (cells : Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m)))) ∧
      ∀ p ∈ xs, Far s (alignToDword (p + 28)))
    (dup : 256 ≤ xs.length ∨ ∃ p ∈ xs, Far s p ∧ Far s (p + 8) ∧
      s.getMem p = (h (request s)).extractLsb' 0 64 ∧ s.getMem (p + 8) = TopHash.high (h (request s))) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 2616 ∧ FixedSegment image h (Eq t) s (request s).blocks 2627 ∧ t.pc = LogHeads.missPC l ∧ LogHeap.Logical.Keeps s t ∧
      t.getMem 0x2008 = s.getMem 0x2008 ∧
      ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) →
        (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) →
        t.getMem z = s.getMem z := by
  let a := h (request s)
  let base := codeBase l
  let z := writeHash (pairState s base) a
  let y := TopHash.pairResult s base a
  let w := TopHash.headed y base
  let A := appending l w
  obtain ⟨p,q,paid⟩ := pair_call_paid h pc pair
  obtain ⟨run,next,data⟩ := pair.reply_shared (Tip.site l).pair (pc.trans at_entry.symm) a
  obtain ⟨space,yslot,ymod⟩ := table.space.move data.toFrame
  have pos : z.pc = loc (seekPC l) (matched l+14) := by
    change codeBase l + 188 + 4 = _
    rw [← OwnerMatched.shift 14,← at_entry,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have test : Walk.test (headBlocks l) 11 z.pc := by
    rw [pos]; cases l <;> decide +kernel
  obtain ⟨r1,q1⟩ := Walk.transfer l (head_old l) (head_new l) test run le_rfl
  obtain ⟨v0,old,tpc,fr,rc⟩ := OwnerMatched.reply (Tip.site l) pc pair table a
  have e : v0 = TopHash.stored y base :=
    Steps.det old (run.trans (space.steps_shared (Tip.site l).pair next))
  subst e
  have se : TopHash.stored y base = LogHeads.oldNext l w :=
    (LogHeads.StoreSite.stored_eq (l := l) space next).symm
  rw [se] at fr rc
  -- v := oldNext l w
  have small : MEMORY_BYTES < 2^64 := by decide
  have nlo := table.space.nodeFrame.lo
  have nhi := table.space.nodeFrame.hi
  have yal : (y.getReg .x4).toNat % 8 = 0 := space.nodeFrame.align
  have yhi : (y.getReg .x4).toNat + 64 ≤ MEMORY_BYTES := space.nodeFrame.hi
  have hmem (o : Word) (ho : o.toNat < 64) : w.getMem (y.getReg .x4 + o) = y.getMem (y.getReg .x4 + o) :=
    TopHash.headed_mem space base o ho
  have hx16 : w.getReg .x16 = TopHash.residue (TopHash.modulus y) (a.extractLsb' 0 64) (TopHash.mid a) :=
    TopHash.headed_x16 data base
  have ymod' : TopHash.modulus y = TopHash.modulus s := ymod
  have yx4 : y.getReg .x4 = s.getReg .x4 := data.toFrame.regs .x4 (by decide)
  have yx6 : y.getReg .x6 = s.getReg .x6 := data.toFrame.regs .x6 (by decide)
  have wx4 : w.getReg .x4 = s.getReg .x4 := (LogHeads.StoreSite.headed_x4 y base).trans yx4
  have Ax4 : A.getReg .x4 = s.getReg .x4 := LogHeads.appending_x4.trans wx4
  have yfr (o : Word) (ho : o.toNat < 64) : y.getMem (s.getReg .x4 + o) = s.getMem (s.getReg .x4 + o) :=
    data.toFrame.mem _ (.inr (by rw [BitVec.toNat_add_of_lt (by omega)]; omega))
  have wfr (o : Word) (ho : o.toNat < 64) : w.getMem (s.getReg .x4 + o) = s.getMem (s.getReg .x4 + o) := by
    rw [← yx4, hmem o ho, yx4, yfr o ho]
  -- memory of the store exit
  obtain ⟨y',parsed,ppos,entry⟩ := fr.saved
  have count := table.count
  have before := table.space.nodeBefore
  have hb := table.before
  have dhi := table.space.dest.hi
  have vmem (z : Word) (hi : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
      (last : z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) :
      w.getMem z = s.getMem z := by
    change (LogHeads.oldNext l w).getMem z = _
    rw [entry.mem _ (by rw [ppos]; exact last), parsed.mem z hi]
  -- the helper's inputs
  have v20 : accessValid (A.getReg .x4 + 20) 4 = true := by
    rw [Ax4]; exact table.space.nodeFrame.valid 20 4 (by decide) (by decide) (by decide)
  have v8 : accessValid (A.getReg .x4 + 8) 4 = true := by
    rw [Ax4]; exact table.space.nodeFrame.valid 8 4 (by decide) (by decide) (by decide)
  have near' : LogHeads.Append.parent A = A.getReg .x6 := by
    rw [LogHeads.parent_appending,LogHeads.appending_x6]
    rw [LogHeads.StoreSite.parent_bridge _ (by rw [LogHeads.StoreSite.headed_x4]; exact yal)
      (by rw [LogHeads.StoreSite.headed_x4]; omega)]
    have pe : TopHash.parent w = TopHash.parent s := by
      unfold TopHash.parent
      rw [LogHeads.StoreSite.headed_x4,hmem 16 (by decide),yx4,yfr 16 (by decide)]
    rw [pe,TopHash.headed_regs y _ .x6 (by decide),yx6]
    exact near
  have lab : (w.getReg .x16).toNat = a.toNat % 2^120 % m := by
    rw [hx16, ymod', table.modEq]
    exact TopHash.residue_eq table.fit a
  have bucketEq : LogHeads.Append.bucket A = LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * (a.toNat % 2^120 % m)) := by
    unfold LogHeads.Append.bucket
    have sh : A.getReg .x16 <<< (2 : Nat) = BitVec.ofNat 64 (4 * (a.toNat % 2^120 % m)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, show A.getReg .x16 = w.getReg .x16 from rfl, lab,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      ring_nf
    have pt : LogHeads.Append.pointer A (A.getReg .x4 + 8) = LogHeads.Append.pointer s (s.getReg .x4 + 8) := by
      unfold LogHeads.Append.pointer
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, Ax4]
      have al : alignToDword (s.getReg .x4 + 8) = s.getReg .x4 + 8 := by
        apply BitVec.eq_of_toNat_eq
        have a8 := table.space.nodeFrame.align
        rw [alignToDword_toNat, BitVec.toNat_add_of_lt (by change _ + 8 < _; omega)]
        change _ + 8 - (_ + 8) % 8 = _ + 8
        omega
      rw [al, show A.getMem (s.getReg .x4 + 8) = w.getMem (s.getReg .x4 + 8) from rfl, wfr 8 (by decide)]
    rw [pt, sh]
  have keepW (zq : Word) (g : Far s (alignToDword zq)) : A.getWord32 zq = s.getWord32 zq := by
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq,
      show A.getMem (alignToDword zq) = w.getMem (alignToDword zq) from rfl, vmem _ (.inr g.1) g.2]
  have chainA : LogHeads.Append.Chain A (LogHeads.Append.bucket A) xs d := by
    rw [bucketEq]
    exact LogHeap.Logical.Chain.keep_word chain (fun zq => Far s (alignToDword zq)) cells.1 cells.2 keepW
  have bad : ¬ LogHeads.Append.Accept (LogHeads.Append.loaded A) xs 256 := by
    rintro ⟨few,all⟩
    rcases dup with big|⟨p,hp,f0,f8,e0,e8⟩
    · omega
    · have diff := all p hp
      unfold LogHeads.Append.Different at diff
      rw [show (LogHeads.Append.loaded A).getMem p = w.getMem p from rfl,
        show (LogHeads.Append.loaded A).getMem (p+8) = w.getMem (p+8) from rfl,
        show (LogHeads.Append.loaded A).getReg .x13 = (LogHeads.oldNext l w).getReg .x13 from rfl,
        show (LogHeads.Append.loaded A).getReg .x15 = (LogHeads.oldNext l w).getReg .x15 from rfl,
        fr.low, fr.highWord, vmem p (.inr f0.1) f0.2, vmem (p+8) (.inr f8.1) f8.2] at diff
      rcases diff with q|q
      · exact q e0
      · exact q e8
  -- the runs
  have hp : w.pc = appendPC l := (TopHash.headed_pc _ _).trans (LogHeads.StoreSite.append_at l)
  have c1 : ∀ u : MachineState, (codeBase l + 236).toNat ≤ u.pc.toNat →
      u.pc.toNat < (codeBase l + 236).toNat + 4 * ((TopHash.code.drop 59).take 17).length →
      ¬ stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c2 : ∀ u : MachineState, (appendPC l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (appendPC l).toNat + 4 * [LogHeads.StoreSite.jalWord l].length → ¬ stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c3 : ∀ u : MachineState, (0x3c54 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x3c54 : Word).toNat + 4 * helperWords.length → ¬ stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have s1 := slice_run (LogHeads.StoreSite.head_new l) c1 (space.head (slice_at (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)) next)
  have s2 := slice_run (LogHeads.StoreSite.jal_site l) c2 (LogHeads.StoreSite.call_slice hp)
  obtain ⟨t1,kh,hrun,hkh,hexact,out⟩ := LogHeads.Append.indexed_exact (s := A) helper_entry helper_site
    rfl v20 v8 near' chainA
  have s3 := slice_run helper_at c3 hrun
  obtain ⟨t1pc,t1mem⟩ := out.miss bad
  have t1reg (x : Reg) (hx : x ∉ LogHeads.Append.clobber) : t1.getReg x = (LogHeads.Append.loaded A).getReg x :=
    out.regs x hx
  -- the virtual exit, for the register frame
  let v' := (LogHeads.oldNext l w).setPC (loc (seekPC l) (matched l + 54))
  have frameV : TopTwins.Frame v' := by
    constructor <;> rw [show v'.getReg .x4 = (LogHeads.oldNext l w).getReg .x4 from rfl]
    exacts [fr.layout.frame.aligned,fr.layout.frame.room]
  obtain ⟨g,_,wg⟩ := OwnerMatched.finish (Tip.site l) (s := v') rfl frameV
  let u := (g.setReg .x1 (t1.getReg .x1)).setReg .x9 (t1.getReg .x9)
  have st := OwnerMatched.stored_root table fr rc wg low (t1.getReg .x1) (t1.getReg .x9)
  have viaU (x : Reg) (hx : x ∉ LogHeads.Append.clobber) (h1 : x ≠ .x1) (h9 : x ≠ .x9)
      (h16 : x ≠ .x16) : t1.getReg x = u.getReg x := by
    change t1.getReg x = ((g.setReg .x1 _).setReg .x9 _).getReg x
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      wg.regs x (by simp [h16]), t1reg x hx]
    have n1 := Ne.symm h1
    have n9 := Ne.symm h9
    have n16 := Ne.symm h16
    simp [v', A, LogHeads.Append.loaded, LogHeads.appending, LogHeads.oldNext,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne, h1, h9, h16, n1, n9, n16]
  obtain ⟨x,y2⟩ := (LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join q1 s1.2) s2.2) s3.2).sound h
  have t1m (z : Word) : t1.getMem z = w.getMem z := by
    unfold MachineState.getMem; rw [t1mem]; rfl
  refine ⟨t1,_,p.trans x,q.trans y2,?_,?_,?_,?_,?_,?_⟩
  · omega
  · exact fixed_tail paid (((r1.trans s1.1).trans s2.1).trans s3.1) (by omega)
  · rw [t1pc, show (LogHeads.Append.loaded A).getReg .x1 = appendPC l + 4 from
      LogHeads.appending_x1 (l := l) (w := w)]
    cases l <;> decide
  · intro r hr
    have k26 : t1.getReg .x26 = s.getReg .x26 := by
      rw [viaU .x26 (by decide) (by decide) (by decide) (by decide), st.veto]; rfl
    simp only [LogHeap.Logical.kept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact k26
      | exact (viaU _ (by decide) (by decide) (by decide) (by decide)).trans (st.regs _ (by decide))
  · rw [t1m]
    change (LogHeads.oldNext l w).getMem 0x2008 = _
    exact rc.tree
  · intro z hi last
    rw [t1m]
    exact vmem z hi last

#print axioms root_miss_paid

theorem root_miss (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (near : TopHash.parent s = s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    {xs : List Word} {d : Word}
    (chain : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m))) xs d)
    (cells : Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m)))) ∧
      ∀ p ∈ xs, Far s (alignToDword (p + 28)))
    (dup : 256 ≤ xs.length ∨ ∃ p ∈ xs, Far s p ∧ Far s (p + 8) ∧
      s.getMem p = (h (request s)).extractLsb' 0 64 ∧ s.getMem (p + 8) = TopHash.high (h (request s))) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 2616 ∧ t.pc = LogHeads.missPC l ∧ LogHeap.Logical.Keeps s t ∧
      t.getMem 0x2008 = s.getMem 0x2008 ∧
      ∀ z : Word, 0x2060 ≤ z.toNat →
        (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) →
        t.getMem z = s.getMem z := by
  obtain ⟨t,k,p,q,b,_,pos,r,m,g⟩ := root_miss_paid h pc pair table near low chain cells dup
  exact ⟨t,k,p,q,b,pos,r,m,fun z hi => g z (.inr hi)⟩

#print axioms root_miss

end Alias29.U2752.SignerLog.Scan.PathWindow.Matched

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span loc)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {li ri : ℕ}

/-- A state that keeps the kept registers, the tree word and every word at or above 0x2060
outside the new slot of the active frame still realizes `H`. -/
theorem MatchAt.realizes_keep (a : MatchAt l I H s li ri)
    (keep : ∀ z : Word, 0x2060 ≤ z.toNat →
      (z.toNat < (lists l H.active).toNat + 32 * H.top.recs.length ∨
        (lists l H.active).toNat + 32 * H.top.recs.length + 32 ≤ z.toNat) →
      t.getMem z = s.getMem z)
    (tree : t.getMem 0x2008 = s.getMem 0x2008) (same : Keeps s t) : Realizes l I H t := by
  have hA := a.here.active.2
  have cl := LowerFrames.count_le l
  have room := a.room
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  have fitA := lists_fit hA
  have r := a.here.real
  have fk (j : ℕ) (hj : j < count l) (off : Word) (ho : off.toNat < 64) :
      t.getMem (addr j + off) = s.getMem (addr j + off) := by
    have e := frame_off (l := l) hj ho
    exact keep _ (by omega) (.inl (by omega))
  have fk0 (j : ℕ) (hj : j < count l) : t.getMem (addr j) = s.getMem (addr j) := by
    have := fk j hj 0 (by decide)
    have z : addr j + (0 : Word) = addr j := by simp
    rwa [z] at this
  refine ⟨fun j lo hj => ?_,fun j lo hj => ?_,fun j lo hj => ?_,fun j lo hj => ?_,r.room,r.root,
    fun j lo hj k hk => ?_,fun j hj b hb => ?_,fun f hf k hk => ?_,tree.trans r.tree,r.regs.congr same⟩
  · exact (r.static j lo hj).transfer (addr_span hj).1
      (fun off m => fk j hj off (frameDwords_spec m).1) (by rw [fk0 j hj])
  · have h4 : t.getMem (addr j + alignToDword (4 : Word)) =
        s.getMem (addr j + alignToDword (4 : Word)) := by
      rw [show alignToDword (4 : Word) = 0 by decide]; exact fk j hj 0 (by decide)
    exact (w32_keep (addr_span hj).1 4 h4).trans (r.finish j lo hj)
  · have h24 : t.getMem (addr j + alignToDword (24 : Word)) =
        s.getMem (addr j + alignToDword (24 : Word)) := by
      rw [show alignToDword (24 : Word) = 24 by decide]; exact fk j hj 24 (by decide)
    exact (w32_keep (addr_span hj).1 24 h24).trans (r.step j lo hj)
  · have h28 : t.getMem (addr j + alignToDword (28 : Word)) =
        s.getMem (addr j + alignToDword (28 : Word)) := by
      rw [show alignToDword (28 : Word) = 24 by decide]; exact fk j hj 24 (by decide)
    exact (w32_keep (addr_span hj).1 28 h28).trans (r.cur j lo hj)
  · have cap : k < capacity l j := lt_of_lt_of_le hk (r.room j lo hj)
    have lowj := lists_ge_frames (l := l) (j := j) (by omega)
    have rk (off : Word) (ho : off.toNat < 32) :
        t.getMem (recAddr l j k + off) = s.getMem (recAddr l j k + off) := by
      have e := rec_off (l := l) hj cap ho
      refine keep _ (by omega) ?_
      rcases Nat.lt_trichotomy j H.active with lt|eq|gt
      · have := lists_before (l := l) lt (by omega); exact .inl (by omega)
      · subst eq
        have : k < H.top.recs.length := hk
        exact .inl (by omega)
      · have := lists_before (l := l) gt (by omega); exact .inr (by omega)
    have r0 := rk 0 (by decide)
    have z : recAddr l j k + (0 : Word) = recAddr l j k := by simp
    rw [z] at r0
    exact (r.recs j lo hj k hk).transfer (rec_span hj cap).1 r0
      (rk 8 (by decide)) (rk 16 (by decide)) (rk 24 (by decide))
  · obtain ⟨d,c⟩ := r.chains j hj b hb
    have c4 : 4 ≤ count l := count_ge l
    have hjc : j < count l := by omega
    have cap := cap23 l hj
    have roomj := r.room j (by omega) hjc
    have fitj := lists_fit hjc
    have low2 := lists_ge_frames (l := l) (j := j) (by omega)
    have alj := lists_align (l := l) (j := j) (by omega)
    have hl := limit_nat (l := l) hjc
    let G : Word → Prop := fun q => (lists l j).toNat ≤ q.toNat ∧
      q.toNat < (lists l j).toNat + 72 * capacity l j ∧
      (j ≠ H.active ∨ (q.toNat < (lists l j).toNat + 32 * H.top.recs.length ∨
        (lists l j).toNat + 32 * capacity l j ≤ q.toNat))
    refine ⟨d,Chain.keep_on c G ?_ ?_ ?_⟩
    · have : (cell l j b).toNat = (lists l j).toNat + 32 * capacity l j + 4 * b := by
        rw [cell,heads,BitVec.toNat_add,hl,w,BitVec.toNat_ofNat]
        omega
      simp only [G]
      refine ⟨by omega,by omega,?_⟩
      by_cases e : j = H.active
      · exact .inr (.inr (by omega))
      · exact .inl e
    · intro p mem
      obtain ⟨k,hk,e⟩ := tagged_mem mem
      have r28 := rec_off (l := l) (k := k) (off := 28) hjc (by omega) (by decide)
      rw [show (28 : Word).toNat = 28 from rfl] at r28
      subst e
      simp only [G]
      rw [r28]
      refine ⟨by omega,by omega,?_⟩
      by_cases e : j = H.active
      · subst e
        have : (H.frame H.active).recs.length = H.top.recs.length := rfl
        exact .inr (.inl (by omega))
      · exact .inl e
    · intro q ⟨lo,hi,sep⟩
      have al := alignToDword_toNat q
      by_cases e : j = H.active
      · subst e
        rcases sep with h|h; exact absurd rfl h
        refine keep _ (by omega) ?_
        rcases h with h|h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · rcases Nat.lt_or_gt_of_ne e with lt|gt
        · have := lists_before (l := l) lt (by omega)
          exact keep _ (by omega) (.inl (by omega))
        · have := lists_before (l := l) gt (by omega)
          exact keep _ (by omega) (.inr (by omega))
  · have lt := source_lt hf hk
    have ge := source_ge hf hk
    exact (keep _ (by omega) (.inl (by omega))).trans (r.triples f hf k hk)

/-- Phase rule 5 at a root child when the helper misses: the bucket of the reply holds 256
records or one with the reply's limbs. The run ends at the miss word, still realizing `H`. -/
theorem MatchAt.run_miss_frame (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (dup : 256 ≤ (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length ∨
      ∃ k, k < H.top.recs.length ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo = (h (pairQuery l I H li ri)).extractLsb' 0 64 ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi = TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      Traverse.StepFrame h s t [pairQuery l I H li ri] 2627 ∧ k ≤ 2616 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l := by
  have rq := a.request
  let v := h (pairQuery l I H li ri)
  have hv : @Eq (BitVec 256) (h (OwnerMatched.request s)) (h (pairQuery l I H li ri)) := by rw [rq]
  have hA := a.here.active.2
  have cl := LowerFrames.count_le l
  have two := a.two
  have room := a.room
  have fit := lists_fit hA
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  have al := lists_align (l := l) (j := H.active) (by omega)
  have half : H.active / 2 = 1 := by rcases one with e|e <;> rw [e]
  have mr := modulus_root l
  have lab : H.label l v < 128 := by
    unfold Heap.label; rw [half]
    have := Nat.mod_lt (v.toNat % 2^120) mr.1
    omega
  have slotN := a.slotN
  have near : TopHash.parent s = s.getReg .x6 := by
    rw [a.here.parent,half,a.here.real.regs.root]
    apply BitVec.eq_of_toNat_eq
    rw [addr_lt (l := l) (by omega)]; rfl
  obtain ⟨d,chain⟩ := a.here.real.chains H.active one (H.label l v) lab
  have ptr : LogHeads.Append.pointer s (s.getReg .x4 + 8) = LogHeap.heads l H.active := by
    unfold LogHeads.Append.pointer
    rw [a.here.frame,(a.here.real.static _ (by omega) hA).limit]
    refine ze_trunc _ ?_
    rw [limit_nat hA]; omega
  have cellEq : LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2))) =
      cell l H.active (H.label l v) := by
    rw [ptr]; rfl
  have cN := cell_nat' (l := l) hA lab
  have alN (q : Word) : (alignToDword q).toNat = q.toNat - q.toNat % 8 := alignToDword_toNat q
  have recN (k : ℕ) (hk : k < H.top.recs.length) (off : Word) (ho : off.toNat < 32) :
      (recAddr l H.active k + off).toNat = (lists l H.active).toNat + 32 * k + off.toNat := by
    exact rec_off hA (lt_trans hk room) ho
  have memT {p : Word} (m : p ∈ tagged l H.top H.active (H.label l v)) :
      ∃ k, k < H.top.recs.length ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) ∧
        p = recAddr l H.active k := tagged_mem' m
  have cells : SignerLog.Scan.PathWindow.Matched.Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (OwnerMatched.request s)).toNat % 2^120 %
        LogHeap.modulus l (H.active / 2))))) ∧
      ∀ p ∈ tagged l H.top H.active (H.label l v), SignerLog.Scan.PathWindow.Matched.Far s (alignToDword (p + 28)) := by
    refine ⟨?_,fun p m => ?_⟩
    · rw [hv,cellEq]
      unfold SignerLog.Scan.PathWindow.Matched.Far
      rw [alN,cN,slotN]
      omega
    · obtain ⟨k,hk,_,rfl⟩ := memT m
      have r28 := recN k hk 28 (by decide)
      simp only [show (28 : Word).toNat = 28 from rfl] at r28
      unfold SignerLog.Scan.PathWindow.Matched.Far
      rw [alN,r28,slotN]
      omega
  have chain' : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (OwnerMatched.request s)).toNat % 2^120 %
        LogHeap.modulus l (H.active / 2)))) (tagged l H.top H.active (H.label l v)) d := by
    rw [hv,cellEq]; exact chain
  have dup' : 256 ≤ (tagged l H.top H.active (H.label l v)).length ∨
      ∃ p ∈ tagged l H.top H.active (H.label l v), SignerLog.Scan.PathWindow.Matched.Far s p ∧
        SignerLog.Scan.PathWindow.Matched.Far s (p + 8) ∧
        s.getMem p = (h (OwnerMatched.request s)).extractLsb' 0 64 ∧
        s.getMem (p + 8) = TopHash.high (h (OwnerMatched.request s)) := by
    rcases dup with big|⟨k,hk,tag,elo,ehi⟩
    · left; rw [tagged_eq,List.length_map]; exact big
    · right
      refine ⟨recAddr l H.active k,?_,?_,?_,?_⟩
      · rw [tagged_eq]
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hk,by simpa using tag⟩)
      · have r0 : (recAddr l H.active k).toNat = (lists l H.active).toNat + 32 * k :=
          rec_nat hA (by omega)
        unfold SignerLog.Scan.PathWindow.Matched.Far; rw [r0,slotN]; omega
      · have r8 := recN k hk 8 (by decide)
        simp only [show (8 : Word).toNat = 8 from rfl] at r8
        unfold SignerLog.Scan.PathWindow.Matched.Far; rw [r8,slotN]; omega
      · have hk' : k < (H.frame H.active).recs.length := hk
        have rc := a.here.real.recs H.active two hA k hk'
        have glo : (H.top.recs.getD k ⟨0,0,0,0,0,0⟩) = (H.frame H.active).recs.get ⟨k,hk'⟩ := by
          simp [Heap.top, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        refine ⟨?_,?_⟩
        · rw [hv,rc.lo,← glo]; exact elo
        · rw [hv,rc.hi,← glo]; exact ehi
  obtain ⟨t,k,pre,trace,cost,paid,tpc,same,tree,keep⟩ :=
    SignerLog.Scan.PathWindow.Matched.root_miss_paid (l := l) h a.pc a.ready a.table near a.low_frame
      chain' cells dup'
  rw [rq] at trace paid
  have hf : HeadFrame s t := by
    intro q lo hi _
    have base := lists_low hA.le
    exact keep q (by omega) (.inl (by rw [slotN]; omega))
  have sm : Traverse.SearchMemory s t := by
    intro z hz
    have base := lists_low hA.le
    have room := a.room
    have bank := Traverse.list_bank (l := l) (j := H.active + 1) hA
    rw [list_step hA] at bank
    exact keep z (by omega) (by rw [slotN]; omega)
  refine ⟨t,k,pre,trace,Traverse.StepFrame.of_run hf sm
    (by simpa [Traverse.queryBlocks] using paid),cost,a.realizes_keep (fun z lo out => keep z (.inr lo) (by rw [slotN]; exact out))
    tree same,tpc⟩

#print axioms MatchAt.run_miss_frame

theorem MatchAt.run_miss_head (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (dup : 256 ≤ (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length ∨
      ∃ k, k < H.top.recs.length ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo = (h (pairQuery l I H li ri)).extractLsb' 0 64 ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi = TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      HeadFrame s t ∧ k ≤ 2616 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l := by
  obtain ⟨t,k,p,q,f,r⟩ := a.run_miss_frame one h dup
  exact ⟨t,k,p,q,f.1,r⟩

theorem MatchAt.run_miss (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (dup : 256 ≤ (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length ∨
      ∃ k, k < H.top.recs.length ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo = (h (pairQuery l I H li ri)).extractLsb' 0 64 ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi = TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      k ≤ 2616 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l := by
  obtain ⟨t,k,pre,tr,_,rest⟩ := a.run_miss_head one h dup
  exact ⟨t,k,pre,tr,rest⟩

#print axioms MatchAt.run_miss_head
#print axioms MatchAt.run_miss

end Alias29.U2752.LogHeap.Logical
