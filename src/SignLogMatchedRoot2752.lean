import SignLogMatchedWalk2752
import SignLogHeapRuleAppend2752
import SignLogHeadAppendExact2752

/-!
The matched pair at a root child on the installed image (cost plan H7c, depth one).

At a join whose parent is the root (`TopHash.parent s = x6`) the append word `appendPC l`
(matched word 42) calls the indexed append helper at 0x3c54, which takes the root branch: it walks
the bucket chain of the new label and, when every record there has limbs different from the reply
and there are fewer than 256 of them, links the new slot into the terminal cell `d` and returns
to `tagPC l` (matched word 54). The three words there store END and branch to the resume word.
No twin scan runs.

* `TopHash.headed_x16`: the label register at the append word is the residue the store writes
  at slot +24, `residue (modulus s) lo mid`.
* `OwnerMatched.stored_root`: the END store applied to the store exit `v` (the earlier-image state
  at matched word 43) gives the match exit `Logical.Stored s u a n m none`; `u` may carry any x1, x9.
* `Matched.root_new`: from the matched word, at most `10·|xs| + 59` steps and the one pair call to
  a state `t` at `OwnerMatched.destination` with a state `u` such that `Stored s u a n m none`,
  `t` keeps every register of `u` outside `LogHeads.Append.clobber`, and `t`'s memory is `u`'s with
  the new slot written into `d`. These are the machine hypotheses of
  `LogHeap.Logical.Appended` (`SignLogHeapRuleAppend2752`).

Hypotheses of `root_new`: those of `nonroot_new` with `near : TopHash.parent s = s.getReg .x6` in
place of `deep`, `0x2060 ≤ x4`, a bucket chain `Append.Chain s c xs d` from
`c = pointer (x4+8) + 4·(a mod 2^120 mod m)` whose cells and records lie at or above 0x2060 and
outside the new slot (`Far`), records with limbs different from the reply `a`, `|xs| < 256`, and
`alignToDword d ≠ x4`. Jointly satisfiable: any matched state at a root child whose label bucket
has fewer than 256 records, none equal to the reply, all in the child's list area (above the
frames, below the new slot) or its head cells (above the slots).
-/

namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

/-- The label register at the append word. -/
theorem headed_x16 {s t : MachineState} {a : BitVec 256} {l r : Word} (data : Parsed t s a l r)
    (b : Word) : (headed s b).getReg .x16 = residue (modulus s) (a.extractLsb' 0 64) (mid a) := by
  simp only [headed, SymState.toState_getReg, storeHead.res, RegFile.get, E.eval, UnOp.eval,
    BinOp.eval, BitVec.add_zero, data.x13, data.x14]
  rfl

end Alias29.U2752.TopHash

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open TopTwins (charge endWord)
open TopHash HT3.Matched
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s v g : MachineState} {a : BitVec 256}

/-- The match exit without a twin scan: the END store applied to the store exit `v`. -/
theorem stored_root (h : Table s n m) (f : Fresh s v a n m) (r : Receipt s v a) {p : Word}
    (wg : Written b i (v.setPC p) g) (low : 0x2060 ≤ (s.getReg .x4).toNat) (x1 x9 : Word) :
    LogHeap.Logical.Stored s ((g.setReg .x1 x1).setReg .x9 x9) a n m none := by
  obtain ⟨y,parsed,pos,entry⟩ := f.saved
  have before := h.before
  have bound := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have count := h.count
  have regs0 := parsed.regs.trans entry.kept (c := TopHash.clobber) (fun _ e => e) (by decide)
  have fx4 := f.frame
  let u := (g.setReg .x1 x1).setReg .x9 x9
  have gm (z : Word) : u.getMem z = if z = v.getReg .x4 then endWord (v.setPC p) else v.getMem z :=
    wg.mem z
  have ne4 (z : Word) (hz : (slot s).toNat ≤ z.toNat) : z ≠ v.getReg .x4 := by
    rw [fx4]; rintro rfl; omega
  have hm (z : Word) (hz : (slot s).toNat ≤ z.toNat) : u.getMem z = v.getMem z := by
    rw [gm, if_neg (ne4 z hz)]
  have early (z : Word) (away : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
      (last : z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) : v.getMem z = s.getMem z := by
    rw [entry.mem _ (by rw [pos]; exact last), parsed.mem z away]
  have hdr : v.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    have := h.space.nodeBefore
    rw [entry.mem _ (.inl (by rw [pos]; omega)), parsed.mem _ (.inr lo)]
  have ureg (x : Reg) (h1 : x ≠ .x1) (h9 : x ≠ .x9) (h16 : x ≠ .x16) : u.getReg x = v.getReg x := by
    change ((g.setReg .x1 x1).setReg .x9 x9).getReg x = v.getReg x
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
    exact wg.regs x (by simp [h16])
  have u4 : u.getReg .x4 = s.getReg .x4 := (ureg .x4 (by decide) (by decide) (by decide)).trans fx4
  have word : u.getMem (s.getReg .x4) = endWord (v.setPC p) := by
    rw [gm, if_pos fx4.symm]
  have position (d : Word) (hd : d.toNat ≤ 24) : (slot s + d).toNat = (slot s).toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have d8 := position 8 (by decide)
  have d16 := position 16 (by decide)
  have d24 := position 24 (by decide)
  change (slot s + 8).toNat = (slot s).toNat + 8 at d8
  change (slot s + 16).toNat = (slot s).toNat + 16 at d16
  change (slot s + 24).toNat = (slot s).toNat + 24 at d24
  refine ⟨fun x hx => ?_,?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,(fun _ e => by cases e),(fun _ e => by cases e),
    (fun z hi nx last _ => ?_),?_⟩
  · have h1 : x ≠ .x1 := fun e => hx (e ▸ List.mem_cons_self)
    have h9 : x ≠ .x9 := fun e => hx (e ▸ by decide)
    have h16 : x ≠ .x16 := fun e => hx (e ▸ by decide)
    rw [ureg x h1 h9 h16]
    exact regs0 x (fun e => hx (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
  · rw [ureg .x26 (by decide) (by decide) (by decide), regs0 _ (by decide)]; rfl
  · unfold TopHash.start
    rw [u4, word, endWord, show (v.setPC p).getReg .x4 = v.getReg .x4 from rfl, fx4,
      (WordMem.extractWord32_replaceWord32_other _ _).2, show (v.setPC p).getMem = v.getMem from rfl,
      hdr]
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have d : (32 : Word).toNat = 32 := rfl
    have hs : TopHash.slot u = ((TopHash.slot s + 32).truncate 32).zeroExtend 64 := by
      unfold TopHash.slot
      rw [u4, word, endWord, (WordMem.extractWord32_replaceWord32_same _ _).2,
        show (v.setPC p).getReg .x8 = v.getReg .x8 from rfl, f.record]
      rfl
    rw [hs]
    change (BitVec.setWidth 64 (BitVec.setWidth 32 (TopHash.slot s + 32))).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [hm _ le_rfl, ← pos, entry.lo]
  · rw [hm _ (by omega), ← pos, entry.hi]
  · rw [hm _ (by omega), ← pos, entry.left]
  · rw [hm _ (by omega), ← pos, entry.right]
  · rw [hm _ (by omega), ← pos, entry.label]
  · rw [hm _ (by omega), ← pos, entry.twin]; rfl
  · rw [gm, if_neg (by rw [fx4]; exact nx), early z hi last]
  · rw [gm, if_neg (by rw [fx4]; intro e; have := congrArg BitVec.toNat e; simp at this; omega)]
    exact r.tree

end Alias29.U2752.OwnerMatched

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

/-- The append helper: the parent test and the indexed bucket walk, 22 words. -/
def helperWords : List (BitVec 32) := LogHeads.Append.entryWords ++ LogHeads.Append.words

theorem helper_at : CodeAt image 0x3c54 helperWords :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem helper_slice : CodeAt (slice 0x3c54 helperWords) 0x3c54 helperWords :=
  slice_at (by decide) (by decide) (by decide)

theorem helper_entry : LogHeads.Append.Entry (slice 0x3c54 helperWords) := by
  have e := CodeAt.sub helper_slice 0 9 (by decide)
  exact e

theorem helper_site : LogHeads.Append.Site (slice 0x3c54 helperWords) := by
  have e := CodeAt.sub helper_slice 9 13 (by decide)
  exact e

theorem tag_at (l : Layer) : tagPC l = loc (seekPC l) (matched l + 54) := by
  cases l <;> decide

/-- Away from the reply area and the new slot. -/
def Far (s : MachineState) (z : Word) : Prop :=
  0x2060 ≤ z.toNat ∧ (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat)

/-- The matched pair at a root child: pair call, reply, store head, helper call, indexed append,
END store, resume branch. -/
theorem root_paid (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (near : TopHash.parent s = s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    {xs : List Word} {d : Word}
    (chain : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m))) xs d)
    (cells : Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m)))) ∧
      ∀ p ∈ xs, Far s (alignToDword (p + 28)))
    (nodes : ∀ p ∈ xs, Far s p ∧ Far s (p + 8) ∧
      (s.getMem p ≠ (h (request s)).extractLsb' 0 64 ∨ s.getMem (p + 8) ≠ TopHash.high (h (request s))))
    (few : xs.length < 256) (dsep : alignToDword d ≠ s.getReg .x4) :
    ∃ t k u, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 10 * xs.length + 59 ∧
      FixedSegment image h (Eq t) s (request s).blocks (10 * xs.length + 76) ∧
      t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7) ∧
      t.getReg .x8 = TopHash.slot s ∧
      t.getReg .x16 = (if s.getReg .x7 = 0 then TopHash.slot s + 32 else s.getReg .x7 - 1) ∧
      LogHeap.Logical.Stored s u (h (request s)) n m none ∧
      RegsPreserved LogHeads.Append.clobber u t ∧
      t.mem = (u.setWord32 d ((TopHash.slot s).truncate 32)).mem := by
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
  have vmem (z : Word) (hi : 0x2060 ≤ z.toNat)
      (last : z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) :
      w.getMem z = s.getMem z := by
    change (LogHeads.oldNext l w).getMem z = _
    rw [entry.mem _ (by rw [ppos]; exact last), parsed.mem z (.inr hi)]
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
      show A.getMem (alignToDword zq) = w.getMem (alignToDword zq) from rfl, vmem _ g.1 g.2]
  have chainA : LogHeads.Append.Chain A (LogHeads.Append.bucket A) xs d := by
    rw [bucketEq]
    exact LogHeap.Logical.Chain.keep_word chain (fun zq => Far s (alignToDword zq)) cells.1 cells.2 keepW
  have ok : LogHeads.Append.Accept (LogHeads.Append.loaded A) xs 256 := by
    refine ⟨few,fun p hp => ?_⟩
    obtain ⟨f0,f8,diff⟩ := nodes p hp
    unfold LogHeads.Append.Different
    rw [show (LogHeads.Append.loaded A).getMem p = w.getMem p from rfl,
      show (LogHeads.Append.loaded A).getMem (p+8) = w.getMem (p+8) from rfl,
      show (LogHeads.Append.loaded A).getReg .x13 = (LogHeads.oldNext l w).getReg .x13 from rfl,
      show (LogHeads.Append.loaded A).getReg .x15 = (LogHeads.oldNext l w).getReg .x15 from rfl,
      fr.low, fr.highWord, vmem p f0.1 f0.2, vmem (p+8) f8.1 f8.2]
    exact diff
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
  obtain ⟨t1,kh,hrun,_,hexact,out⟩ := LogHeads.Append.indexed_exact (s := A) helper_entry helper_site
    rfl v20 v8 near' chainA
  have s3 := slice_run helper_at c3 hrun
  have kb := hexact ok
  obtain ⟨t1pc,t1mem⟩ := out.saved ok
  have t1reg (x : Reg) (hx : x ∉ LogHeads.Append.clobber) : t1.getReg x = (LogHeads.Append.loaded A).getReg x :=
    out.regs x hx
  have t1x4 : t1.getReg .x4 = s.getReg .x4 := (t1reg .x4 (by decide)).trans Ax4
  have t1x7 : t1.getReg .x7 = s.getReg .x7 := by
    rw [t1reg .x7 (by decide)]
    change w.getReg .x7 = s.getReg .x7
    rw [TopHash.headed_regs y _ .x7 (by decide)]
    exact data.toFrame.regs .x7 (by decide)
  have t1x8 : t1.getReg .x8 = TopHash.slot s := by
    rw [t1reg .x8 (by decide)]
    exact fr.record
  have frame1 : TopTwins.Frame t1 := by
    constructor <;> rw [t1x4, ← fr.frame]
    exacts [fr.layout.frame.aligned,fr.layout.frame.room]
  have tpos : t1.pc = loc (seekPC l) (matched l + 54) := by
    rw [t1pc, ← tag_at l,
      show (LogHeads.Append.loaded A).getReg .x1 = appendPC l + 4 from LogHeads.appending_x1 (l := l) (w := w)]
    cases l <;> decide
  obtain ⟨tf,steps,wf⟩ := OwnerMatched.finish (Tip.site l) tpos frame1
  have okT : Walk.test (tailBlocks l) 6 t1.pc := by rw [tpos]; cases l <;> decide +kernel
  obtain ⟨finish,done⟩ := (Walk.transfer l (tail_old l) (tail_new l) okT steps (charge_le' _))
  -- the virtual exit
  let v' := (LogHeads.oldNext l w).setPC (loc (seekPC l) (matched l + 54))
  have frameV : TopTwins.Frame v' := by
    constructor <;> rw [show v'.getReg .x4 = (LogHeads.oldNext l w).getReg .x4 from rfl]
    exacts [fr.layout.frame.aligned,fr.layout.frame.room]
  obtain ⟨g,_,wg⟩ := OwnerMatched.finish (Tip.site l) (s := v') rfl frameV
  let u := (g.setReg .x1 (tf.getReg .x1)).setReg .x9 (tf.getReg .x9)
  have st := OwnerMatched.stored_root table fr rc wg low (tf.getReg .x1) (tf.getReg .x9)
  obtain ⟨x,y2⟩ := (LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join q1 s1.2) s2.2) s3.2) done).sound h
  refine ⟨tf,_,u,p.trans x,q.trans y2,?_,?_,?_,?_,?_,st,?_,?_⟩
  · have := charge_le' (t1.getReg .x7)
    omega
  · apply fixed_tail paid ((((r1.trans s1.1).trans s2.1).trans s3.1).trans finish)
    have := charge_le' (t1.getReg .x7)
    omega
  · rw [wf.pc,t1x7]
  · rw [wf.regs .x8 (by decide),t1x8]
  · rw [wf.cursor,t1x7,t1x8]
  · intro x hx
    by_cases h9 : x = .x9
    · subst h9; rfl
    by_cases h1 : x = .x1
    · subst h1; rfl
    have h16 : x ≠ .x16 := fun e => hx (e ▸ by decide)
    change tf.getReg x = ((g.setReg .x1 _).setReg .x9 _).getReg x
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      wg.regs x (by simp [h16]), wf.regs x (by simp [h16]), t1reg x hx]
    have n1 := Ne.symm h1
    have n9 := Ne.symm h9
    have n16 := Ne.symm h16
    simp [v', A, LogHeads.Append.loaded, LogHeads.appending, LogHeads.oldNext,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne, h1, h9, h16, n1, n9, n16]
  · funext zz
    change tf.getMem zz = (u.setWord32 d ((TopHash.slot s).truncate 32)).getMem zz
    have wm := wf.mem zz
    have gm := wg.mem
    rw [wm, WordMem.setWord32_eq, t1x4]
    have t1m (q : Word) : t1.getMem q = (w.setWord32 d ((TopHash.slot s).truncate 32)).getMem q := by
      have e1 : t1.getMem q = ((LogHeads.Append.loaded A).setWord32 d
          (((LogHeads.Append.loaded A).getReg .x8).truncate 32)).getMem q := by
        unfold MachineState.getMem; rw [t1mem]
      rw [e1, show (LogHeads.Append.loaded A).getReg .x8 = w.getReg .x8 from rfl,
        show w.getReg .x8 = (LogHeads.oldNext l w).getReg .x8 from rfl, fr.record]
      rfl
    have ux4 : (LogHeads.oldNext l w).getReg .x4 = s.getReg .x4 := fr.frame
    by_cases za : zz = alignToDword d
    · subst za
      rw [if_neg dsep, MachineState.getMem_setMem_eq, t1m, WordMem.setWord32_eq,
        MachineState.getMem_setMem_eq]
      change _ = replaceWord32 (g.getMem _) _ _
      rw [gm, show v'.getReg .x4 = s.getReg .x4 from ux4, if_neg dsep]
      rfl
    · rw [MachineState.getMem_setMem_ne za]
      change _ = g.getMem zz
      rw [gm, show v'.getReg .x4 = s.getReg .x4 from ux4]
      by_cases z4 : zz = s.getReg .x4
      · rw [if_pos z4, if_pos z4]
        unfold TopTwins.endWord
        rw [t1x4, t1x8, t1m, WordMem.setWord32_eq, MachineState.getMem_setMem_ne (by rw [← z4]; exact za)]
        rw [show v'.getReg .x4 = s.getReg .x4 from ux4,
          show v'.getReg .x8 = (LogHeads.oldNext l w).getReg .x8 from rfl, fr.record]
        rfl
      · rw [if_neg z4, if_neg z4, t1m, WordMem.setWord32_eq, MachineState.getMem_setMem_ne za]
        rfl

#print axioms root_paid

theorem root_new (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (near : TopHash.parent s = s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat)
    {xs : List Word} {d : Word}
    (chain : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m))) xs d)
    (cells : Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (request s)).toNat % 2^120 % m)))) ∧
      ∀ p ∈ xs, Far s (alignToDword (p + 28)))
    (nodes : ∀ p ∈ xs, Far s p ∧ Far s (p + 8) ∧
      (s.getMem p ≠ (h (request s)).extractLsb' 0 64 ∨ s.getMem (p + 8) ≠ TopHash.high (h (request s))))
    (few : xs.length < 256) (dsep : alignToDword d ≠ s.getReg .x4) :
    ∃ t k u, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 10 * xs.length + 59 ∧
      t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7) ∧
      t.getReg .x8 = TopHash.slot s ∧
      t.getReg .x16 = (if s.getReg .x7 = 0 then TopHash.slot s + 32 else s.getReg .x7 - 1) ∧
      LogHeap.Logical.Stored s u (h (request s)) n m none ∧
      RegsPreserved LogHeads.Append.clobber u t ∧
      t.mem = (u.setWord32 d ((TopHash.slot s).truncate 32)).mem := by
  obtain ⟨t,k,u,p,q,b,_,r⟩ := root_paid h pc pair table near low chain cells nodes few dsep
  exact ⟨t,k,u,p,q,b,r⟩

#print axioms root_new

end Alias29.U2752.SignerLog.Scan.PathWindow.Matched
