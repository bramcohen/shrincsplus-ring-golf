import SignLogHeapTraverse2752
import SignLogTipRun2752
import SignLowerTipIndex

/-!
Phase rule 3 of the paid traversal: one tip (cost plan H3, logical side), and the `tip` rule of
`SignLogHeapTraverse2752.Rules`.

* `Heap.tipped l H v tw`: the active frame gets the tip record `tipRec` (low limb of the reply
  `v`, `Signer.Scan.Attached.Route.LowerCall.Tip.high l v`, links the record count and zero, label `tipLabel`, flag of `tw`), and the
  twin `tw`, if any, is flagged; the veto bit is set when there is a twin.
* `TipAt l I H s`: `Here` at seek word 65 with room and `count l / 2 ≤ H.active`;
  `TipAt.of_case` derives it from the `tip` phase of `SignLogHeapTraverse2752`
  (`seekCase l H = .tip`).
* `TipAt.ready`: the machine preconditions `PathWindow.Ready` of `SignLogTipRun2752` with
  `n = H.top.recs.length`, read from `Realizes`: ports, the triple pointer (the input triple of
  `LowerFrames.leafIndex l H.active`), the store space, START, END, the parent frame. `TipAt.nonce`:
  the live nonce is the record count.
* `TipExit l s t v n lk lab tw`: the exit of `tip_run` restated against the tip word state `s`
  (`exit_of`, `twin_of`).
* The transfer lemmas of `SignLogHeapRuleMatch2752` (`MatchAt.static` to `MatchAt.transfer`),
  restated for `TipAt` and `TipExit`, give `Realizes l I (H.tipped l v tw)` at the exit, and
  `TipAt.resume` gives `AtResume` with `tw = firstTwin` of the reply's two limbs.
* `tip_step`: the `tip` rule. One tip costs at most `drawSteps l + 7n + 30 ≤ 7n + 90` steps, which
  one body (`160` fixed steps and `7n` loop steps) covers; the rank falls through `remaining`.

Hypotheses: `tip_step` takes the ledger invariant for a tip, `tipInv`, of the same shape as
`Rules.matchInv`. There are no others; every machine fact is read from `Realizes`.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span loc)
open Uniform2752.JoinLabel (Fits divisor)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t z : MachineState} {j k m : ℕ} {h : Hash}

/-- A tip record with links `lk, 0`, label `lab` and flag `flag`. -/
def tipRec (l : Layer) (v : BitVec 256) (lk lab flag : BitVec 32) : Rec :=
  ⟨v.extractLsb' 0 64,Signer.Scan.Attached.Route.LowerCall.Tip.high l v,lk,0,lab,flag⟩

/-- The label of a tip reply: its residue for the parent's modulus. -/
def tipLabel (l : Layer) (H : Heap) (v : BitVec 256) : BitVec 32 :=
  (TopHash.residue (divisor (LogHeap.modulus l (H.active / 2))) (v.extractLsb' 0 64)
    (Signer.Scan.Attached.Route.LowerCall.Tip.middle l v)).truncate 32

/-- The active frame after the tip: the twin, if any, is flagged and the new record appended. -/
def tipFrame (l : Layer) (H : Heap) (v : BitVec 256) (tw : Option ℕ) : Frame :=
  let rs := H.top.recs
  let rs' := match tw with
    | none => rs
    | some i => rs.set i (rs.getD i ⟨0,0,0,0,0,0⟩).flagged
  ⟨rs' ++ [tipRec l v ((w H.top.recs.length).truncate 32) (tipLabel l H v) (if tw.isSome then 1 else 0)],
    H.top.step,H.top.cur⟩

/-- The heap after a tip. -/
def Heap.tipped (l : Layer) (H : Heap) (v : BitVec 256) (tw : Option ℕ) : Heap :=
  { frame := Function.update H.frame H.active (tipFrame l H v tw)
    active := H.active
    veto := H.veto || tw.isSome }

/-- The state at the tip word of the active frame. -/
structure TipAt (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  here : Here l I H s
  pc : s.pc = loc (seekPC l) 65
  room : H.top.recs.length < capacity l H.active
  tip : count l / 2 ≤ H.active

theorem TipAt.of_case (a : Here l I H s) (pc : s.pc = loc (seekPC l) 65)
    (c : seekCase l H = .tip) : TipAt l I H s := by
  unfold seekCase at c
  by_cases h1 : H.active = 1
  · rw [if_pos h1] at c
    split_ifs at c <;> cases c
  rw [if_neg h1] at c
  by_cases h2 : capacity l H.active ≤ H.top.recs.length
  · rw [if_pos h2] at c; cases c
  rw [if_neg h2] at c
  by_cases h3 : count l / 2 ≤ H.active
  · exact ⟨a,pc,by omega,h3⟩
  rw [if_neg h3] at c
  split_ifs at c <;> cases c

theorem count_big (l : Layer) : 1024 ≤ count l := by cases l <;> decide

private theorem tip_count_even (l : Layer) : count l % 2 = 0 := by cases l <;> decide

theorem TipAt.four (a : TipAt l I H s) : 4 ≤ H.active := by
  have := a.tip; have := count_big l; omega

theorem TipAt.two (a : TipAt l I H s) : 2 ≤ H.active := by have := a.four; omega

theorem TipAt.pmod (a : TipAt l I H s) : LogHeap.modulus l (H.active / 2) ≠ 0 := by
  intro e
  have t := (LogHeap.tip_test l (H.active / 2)).1 (by rw [e]; rfl)
  have := a.here.active.2
  have := tip_count_even l
  omega

theorem tri_nat {f : ℕ} (hf : f < 992) : (72 * w f + 0x80000 : Word).toNat = 72 * f + 0x80000 := by
  have h1 : (w f).toNat = f := by rw [w,BitVec.toNat_ofNat]; omega
  have h2 : (72 * w f : Word).toNat = 72 * f := by
    rw [BitVec.toNat_mul,h1,show (72 : Word).toNat = 72 from rfl]; omega
  rw [BitVec.toNat_add,h2,show (0x80000 : Word).toNat = 0x80000 from rfl]; omega

theorem tri_eq {f : ℕ} (hf : f < 992) :
    ((72 * w f + 0x80000 : Word).truncate 32).zeroExtend 64 = source f 0 := by
  have e := tri_nat hf
  rw [ze_trunc _ (by rw [e]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [e,source,w,BitVec.toNat_ofNat]
  omega

/-- The triple pointer of the active tip frame is its input triple. -/
theorem TipAt.triple (a : TipAt l I H s) :
    TopHash.triple s = source (LowerFrames.leafIndex l H.active) 0 := by
  have hj := a.here.active.2
  have st := a.here.static.triple a.tip
  rw [LowerFrames.leaf_index a.tip hj,← a.here.frame,w32 a.here.al s 40,
    show alignToDword (40 : Word) = 40 by decide,show byteOffset (40 : Word) / 4 = 0 by decide] at st
  have hf := LowerFrames.leafIndex_lt (l := l) a.tip hj
  have cl := LowerFrames.count_le l
  unfold TopHash.triple
  rw [st]
  exact tri_eq (by omega)

/-- The live nonce is the record count. -/
theorem TipAt.nonce (a : TipAt l I H s) : TopHash.nonce s = w H.top.recs.length := by
  have hj := a.here.active.2
  have room := a.room
  have fit := lists_fit hj
  show (TopHash.slot s - TopHash.start s) >>> (5 : Nat) = _
  rw [a.here.slot a.two,a.here.start]
  apply BitVec.eq_of_toNat_eq
  have r := rec_toNat hj (Nat.le_of_lt room)
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_sub,r,w,BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem TipAt.ready (a : TipAt l I H s) :
    SignerLog.Scan.PathWindow.Ready l H.top.recs.length s := by
  have hj := a.here.active.2
  have := LowerFrames.count_le l
  have two := a.two
  have four := a.four
  have room := a.room
  have fit := lists_fit hj
  have low := lists_low (l := l) (j := H.active) (by omega)
  have al := lists_align (l := l) (j := H.active) (by omega)
  have x4 := addr_lt (l := l) hj
  have pj : H.active / 2 < count l := by omega
  have p4 := addr_lt (l := l) pj
  have slotN : (TopHash.slot s).toNat = (lists l H.active).toNat + 32 * H.top.recs.length := by
    rw [a.here.slot two,rec_toNat hj (by omega)]
  have frame := a.here.frame
  have r := a.here.real.regs
  have hf := LowerFrames.leafIndex_lt (l := l) a.tip hj
  have tr : (TopHash.triple s).toNat = 0x80000 + 72 * LowerFrames.leafIndex l H.active := by
    rw [a.triple,source,w,BitVec.toNat_ofNat]; omega
  refine ⟨by rw [a.pc]; rfl,⟨⟨r.mode,r.packet,r.size,r.output,r.radix⟩,
      hspan a.here.span (by rw [frame,x4]; omega) le_rfl,⟨by omega,?_,?_⟩⟩,r.batch,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [tr]; unfold MEMORY_BYTES; omega
  · rw [tr]; omega
  · exact hspan a.here.span (by rw [frame,x4]; omega) le_rfl
  · rw [a.here.parent]; exact hspan (addr_span pj) (by rw [p4]; omega) le_rfl
  · rw [a.here.slot two]; exact hspan (rec_span hj room) (by rw [← a.here.slot two]; omega) le_rfl
  · rw [frame,x4,slotN]; omega
  · rw [a.here.parent,p4,slotN]; omega
  · rw [frame,x4,a.here.start]; omega
  · rw [a.here.start]; exact al
  · rw [a.here.start,slotN]
  · rw [a.here.parent,r.root]
    intro e
    have := congrArg BitVec.toNat e
    rw [p4,show (0x92040 : Word).toNat = 0x92040 from rfl] at this
    omega
  · rw [frame,x4]; omega

/-- The exit of one tip against the state at the tip word. -/
structure TipExit (l : Layer) (s t : MachineState) (v : BitVec 256) (n : ℕ) (lk lab : BitVec 32)
    (tw : Option ℕ) : Prop where
  regs : RegsPreserved (.x1 :: HT3.Matched.changed) s t
  veto : t.getReg .x26 = if tw.isSome then 1 else s.getReg .x26
  startEq : TopHash.start t = TopHash.start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  lo : t.getMem (TopHash.slot s) = v.extractLsb' 0 64
  hi : t.getMem (TopHash.slot s + 8) = Signer.Scan.Attached.Route.LowerCall.Tip.high l v
  left : extractWord32 (t.getMem (TopHash.slot s + 16)) 0 = lk
  right : extractWord32 (t.getMem (TopHash.slot s + 16)) 1 = 0
  label : extractWord32 (t.getMem (TopHash.slot s + 24)) 0 = lab
  newFlag : extractWord32 (t.getMem (TopHash.slot s + 24)) 1 = if tw.isSome then 1 else 0
  twinLt : ∀ i, tw = some i → i < n
  twin : ∀ i, tw = some i →
    t.getMem (HT3.Matched.old s i + 24) = TopTwins.flag (s.getMem (HT3.Matched.old s i + 24))
  keep : ∀ x : Word, (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat) → x ≠ s.getReg .x4 →
    (x.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ x.toNat) →
    (∀ i, tw = some i → x ≠ HT3.Matched.old s i + 24) → t.getMem x = s.getMem x
  tree : t.getMem 0x2008 = s.getMem 0x2008
  record : t.getReg .x8 = TopHash.slot s
  cursor : t.getReg .x16 = TopHash.slot s + 32

section Exit
variable {n : ℕ} {v : BitVec 256} {tw : Option ℕ}

theorem old24_nat (r : SignerLog.Scan.PathWindow.Ready l n s) {i : ℕ} (hi : i < n) (d : ℕ) (hd : d < 32) :
    (HT3.Matched.old s i + BitVec.ofNat 64 d).toNat = (TopHash.start s).toNat + 32 * i + d := by
  have := r.count
  have := r.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have o : (HT3.Matched.old s i).toNat = (TopHash.start s).toNat + 32 * i := by
    rw [HT3.Matched.old,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add,o,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem exit_of (r : SignerLog.Scan.PathWindow.Ready l n s) (d : Signer.Scan.Attached.Route.LowerCall.Tip.Draw.Reduced h l s t)
    (st0 : TopHash.start t = TopHash.start s) (sl : TopHash.slot t = TopHash.slot s)
    (md : TopHash.modulus t = TopHash.modulus s)
    (st : SignerLog.Scan.PathWindow.TipStore.TipStored l t z v n tw) :
    TipExit l s z v n ((TopHash.nonce s).truncate 32)
      ((TopHash.residue (TopHash.modulus s) (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.middle l v)).truncate 32) tw := by
  have f := d.frame
  have e4 : t.getReg .x4 = s.getReg .x4 := f.regs .x4 (by decide)
  have oe (i : ℕ) : HT3.Matched.old t i = HT3.Matched.old s i := by unfold HT3.Matched.old; rw [st0]
  have hS := r.before
  have low := r.low
  refine ⟨f.regs.trans st.regs (by decide) (by decide),?_,st.startEq.trans st0,?_,?_,?_,?_,?_,?_,?_,
    st.twinLt,fun i e => ?_,fun x lo nx gap tw' => ?_,st.tree.trans f.tree,?_,?_⟩
  · rw [st.veto,f.regs .x26 (by decide)]
  · rw [st.endEq,sl]
  · rw [← sl]; exact st.lo
  · rw [← sl]; exact st.hi
  · rw [← sl,st.left,d.nonce]
  · rw [← sl]; exact st.right
  · rw [← sl,st.label,md]
  · rw [← sl]; exact st.newFlag
  · have hi := st.twinLt i e
    have b := old24_nat r hi 24 (by decide)
    have q := st.twin i e
    rw [oe] at q
    rw [q,f.mem _ (.inr (by change _ ≤ (HT3.Matched.old s i + BitVec.ofNat 64 24).toNat; omega))]
  · rw [st.keep x lo (by rw [e4]; exact nx) (by rw [sl]; exact gap) (fun i e => by rw [oe]; exact tw' i e),
      f.mem x lo]
  · rw [← sl]; exact st.record
  · rw [← sl]; exact st.cursor

theorem twin_of (r : SignerLog.Scan.PathWindow.Ready l n s) (d : Signer.Scan.Attached.Route.LowerCall.Tip.Draw.Reduced h l s t)
    (st0 : TopHash.start t = TopHash.start s)
    (first : SignerLog.Scan.PathWindow.TipStore.TipTwin l t v n tw) :
    SignerLog.Scan.PathWindow.TipStore.TipTwin l s v n tw := by
  have f := d.frame
  have hS := r.before
  have low := r.low
  have eq (i : ℕ) (hi : i < n) :
      SignerLog.Scan.PathWindow.TipStore.equal l t v i ↔ SignerLog.Scan.PathWindow.TipStore.equal l s v i := by
    have o0 := old24_nat r hi 0 (by decide)
    have o8 := old24_nat r hi 8 (by decide)
    have z0 : HT3.Matched.old s i + BitVec.ofNat 64 0 = HT3.Matched.old s i := by simp
    rw [z0] at o0
    have oe : HT3.Matched.old t i = HT3.Matched.old s i := by unfold HT3.Matched.old; rw [st0]
    unfold SignerLog.Scan.PathWindow.TipStore.equal
    rw [oe,f.mem _ (.inr (by omega)),
      f.mem _ (.inr (by change _ ≤ (HT3.Matched.old s i + BitVec.ofNat 64 8).toNat; omega))]
  cases tw with
  | none => exact fun i hi e => first i hi ((eq i hi).mpr e)
  | some i =>
    obtain ⟨hi,before,hit⟩ := first
    exact ⟨hi,fun j hj e => before j hj ((eq j (by omega)).mpr e),(eq i hi).mp hit⟩

end Exit

theorem TipAt.old (a : TipAt l I H s) (i : ℕ) :
    HT3.Matched.old s i = recAddr l H.active i := by
  rw [HT3.Matched.old,a.here.start]; rfl


theorem TipAt.equal_iff (a : TipAt l I H s) {v : BitVec 256} {i : ℕ}
    (hi : i < H.top.recs.length) :
    SignerLog.Scan.PathWindow.TipStore.equal l s v i ↔
      ((H.top.recs[i]).lo = v.extractLsb' 0 64 ∧ (H.top.recs[i]).hi = Signer.Scan.Attached.Route.LowerCall.Tip.high l v) := by
  have r := a.here.real.recs H.active a.two a.here.active.2 i hi
  rw [SignerLog.Scan.PathWindow.TipStore.equal,a.old,r.lo,r.hi]
  rfl

theorem TipAt.twin_eq (a : TipAt l I H s) {v : BitVec 256} {tw : Option ℕ}
    (first : SignerLog.Scan.PathWindow.TipStore.TipTwin l s v H.top.recs.length tw) :
    tw = firstTwin H.top.recs (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.high l v) := by
  cases tw with
  | none =>
    symm
    rw [firstTwin,List.findIdx?_eq_none_iff]
    intro r mem
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
    have := first i hi
    rw [a.equal_iff hi,e] at this
    simpa [Bool.and_eq_true,beq_iff_eq] using this
  | some i =>
    obtain ⟨hi,before,hit⟩ := first
    symm
    rw [firstTwin,List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi,?_,?_⟩
    · have := (a.equal_iff hi).1 hit
      simp [this.1,this.2]
    · intro j hj
      have := before j hj
      rw [a.equal_iff (by omega)] at this
      simpa [Bool.and_eq_true,beq_iff_eq] using this



/-! ### Transfer -/
section Transfer
variable {v : BitVec 256} {n : ℕ} {lk lab : BitVec 32} {tw : Option ℕ}


theorem TipExit.x4 (st : TipExit l s t v n lk lab tw) : t.getReg .x4 = s.getReg .x4 :=
  st.regs .x4 (by decide)

theorem TipExit.twin_lt (st : TipExit l s t v n lk lab tw) {i : ℕ} (e : tw = some i) : i < n := by
  exact st.twinLt i e

theorem TipAt.slotN (a : TipAt l I H s) :
    (TopHash.slot s).toNat = (lists l H.active).toNat + 32 * H.top.recs.length := by
  rw [a.here.slot a.two,rec_toNat a.here.active.2 (by have := a.room; omega)]

/-- The basic keep rule, in terms of the logical layout. -/
theorem TipAt.keepAway (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z := by
  have room := a.room
  refine st.keep z lo (by rw [a.here.frame]; exact fun e => nx (congrArg BitVec.toNat e))
    (by rw [a.slotN,← hn]; exact out) (fun i e => ?_)
  have := st.twin_lt e
  rw [a.old]
  intro q
  apply nt i e
  rw [q,rec_off a.here.active.2 (by omega) (by decide)]
  rfl

#print axioms TipAt.triple
#print axioms TipAt.ready
#print axioms TipAt.keepAway

theorem TipAt.keepAt (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z := by
  exact a.keepAway st hn z (.inr lo) nx out nt

#print axioms TipAt.keepAt

theorem TipAt.searchMemory (a : TipAt l I H s)
    (st : TipExit l s t v H.top.recs.length lk lab tw) : Traverse.SearchMemory s t := by
  intro z hz
  have ha := a.here.active.2
  have base := lists_low ha.le
  have ct := LowerFrames.count_le l
  have room := a.room
  have bank := Traverse.list_bank (l := l) (j := H.active + 1) ha
  rw [list_step ha] at bank
  refine a.keepAway st rfl z (by omega) (by rw [addr_lt ha]; omega) (by omega) ?_
  intro i e
  have := st.twinLt i e
  omega

#print axioms TipAt.searchMemory

theorem TipAt.frame_keep (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) {off : Word} (ho : off.toNat < 64)
    (ne : j ≠ H.active ∨ off.toNat ≠ 0) :
    t.getMem (addr j + off) = s.getMem (addr j + off) := by
  have e := frame_off (l := l) hj ho
  have x := addr_lt (l := l) a.here.active.2
  have low := lists_ge_frames (l := l) (j := H.active) (by have := a.here.active.2; omega)
  have cl := LowerFrames.count_le l
  have ne' : j ≠ H.active ∨ off.toNat ≠ 0 := ne
  refine a.keepAt st hn _ (by omega) (by rw [e,x]; rcases ne' with h|h <;> omega)
    (.inl (by omega)) (fun i _ => by omega)


theorem TipAt.first_word (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) :
    extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 := by
  by_cases e : j = H.active
  · subst e
    have := st.startEq
    rw [TopHash.start,TopHash.start,st.x4,a.here.frame] at this
    exact ze_inj this
  · have z : addr j + (0 : Word) = addr j := by simp
    have := a.frame_keep st hn hj (off := 0) (by decide) (.inl e)
    rw [z] at this
    rw [this]

theorem TipAt.static (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (lo : 1 ≤ j) (hj : j < count l) : Static l j t :=
  (a.here.real.static j lo hj).transfer (addr_span hj).1
    (fun off m => a.frame_keep st hn hj (frameDwords_spec m).1 (.inr (frameDwords_spec m).2))
    (a.first_word st hn hj)

theorem TipAt.word24 (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (off : Word)
    (e : alignToDword off = 24) :
    t.getWord32 (addr j + off) = s.getWord32 (addr j + off) :=
  w32_keep (addr_span hj).1 off (by rw [e]; exact a.frame_keep st hn hj (by decide) (.inr (by decide)))

theorem TipAt.finish_active (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) :
    t.getWord32 (addr H.active + 4) = (recAddr l H.active (n+1)).truncate 32 := by
  have hj := a.here.active.2
  have room := a.room
  have fit := lists_fit hj
  have e := st.endEq
  rw [a.slotN,TopHash.slot,st.x4,a.here.frame] at e
  rw [w32_hi (addr_span hj).1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at e
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,rec_toNat hj (by omega)]
  have := (extractWord32 (t.getMem (addr H.active)) 1).isLt
  omega

theorem TipAt.finish_other (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (ne : j ≠ H.active) :
    t.getWord32 (addr j + 4) = s.getWord32 (addr j + 4) := by
  have z : addr j + (0 : Word) = addr j := by simp
  rw [w32_hi (addr_span hj).1,w32_hi (addr_span hj).1]
  have := a.frame_keep st hn hj (off := 0) (by decide) (.inl ne)
  rw [z] at this
  rw [this]

theorem TipAt.source_keep (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {f k : ℕ} (hf : f < Alias29.U2752.LogHeap.Logical.leaves l)
    (hk : k < 9) : t.getMem (source f k) = s.getMem (source f k) := by
  have lt := source_lt hf hk
  have ge := source_ge hf hk
  have x := addr_lt (l := l) a.here.active.2
  have low := lists_ge_frames (l := l) (j := H.active) (by have := a.here.active.2; omega)
  refine a.keepAt st hn _ (by omega) (by rw [x]; omega) (.inl (by omega)) (fun i _ => by omega)

theorem TipAt.regs (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw) :
    Regs (H.tipped l v tw) t := by
  have r := a.here.real.regs
  have k (x : Reg) (h : x ∉ .x1 :: HT3.Matched.changed) : t.getReg x = s.getReg x := st.regs x h
  refine ⟨(k _ (by decide)).trans r.state,(k _ (by decide)).trans r.control,
    (k _ (by decide)).trans r.mode,(k _ (by decide)).trans r.root,
    (k _ (by decide)).trans r.batch,(k _ (by decide)).trans r.packet,
    (k _ (by decide)).trans r.size,(k _ (by decide)).trans r.output,?_,
    (k _ (by decide)).trans r.radix⟩
  rw [st.veto]
  cases tw <;> simp [Heap.tipped,r.veto]



theorem TipAt.rec_keep (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) (off : Word) (ho : off.toNat < 32)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → (k ≠ i ∨ off.toNat ≠ 24))) :
    t.getMem (recAddr l j k + off) = s.getMem (recAddr l j k + off) := by
  have e := rec_off (l := l) hj hk ho
  have hA := a.here.active.2
  have x := addr_lt (l := l) hA
  have cl := LowerFrames.count_le l
  have room := a.room
  have lowj := lists_ge_frames (l := l) (j := j) (by omega)
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  have fitj := lists_fit hj
  have fitA := lists_fit hA
  have tl : ∀ i, tw = some i → i < n := fun i q => st.twin_lt q
  refine a.keepAt st hn _ (by omega) (by rw [e,x]; omega) ?_ ?_
  · rcases ne with ne|⟨ja,kn,_⟩
    · rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · have := lists_before (l := l) lt (by omega); exact .inl (by omega)
      · have := lists_before (l := l) gt (by omega); exact .inr (by omega)
    · subst ja; exact .inl (by omega)
  · intro i q
    have := tl i q
    rcases ne with ne|⟨ja,kn,f⟩
    · rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · have := lists_before (l := l) lt (by omega); omega
      · have := lists_before (l := l) gt (by omega); omega
    · subst ja; rcases f i q with h|h <;> omega

/-- A bucket chain of a root child survives the match. At the active frame itself this needs
no twin, which holds at depth one. -/
theorem TipAt.chains (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j = 2 ∨ j = 3) (ne : j ≠ H.active ∨ tw = none)
    {b : ℕ} (hb : b < 128) {d : Word}
    (c : LogHeads.Append.Chain s (cell l j b) (tagged l (H.frame j) j b) d) :
    LogHeads.Append.Chain t (cell l j b) (tagged l (H.frame j) j b) d := by
  have hA := a.here.active.2
  have cl := LowerFrames.count_le l
  have deep := a.two
  have c4 : 4 ≤ count l := count_ge l
  have hjc : j < count l := by omega
  have cap := cap23 l hj
  have room := a.here.real.room j (by omega) hjc
  have fitj := lists_fit hjc
  have step := list_step (l := l) (j := j) (by omega)
  have low2 := lists_ge_frames (l := l) (j := j) (by omega)
  have alj := lists_align (l := l) (j := j) (by omega)
  have x := addr_lt (l := l) hA
  have tl : ∀ i, tw = some i → i < n := fun i q => st.twin_lt q
  have arm := a.room
  have fitA := lists_fit hA
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  -- the cells of frame j, kept apart from the new slot
  let G : Word → Prop := fun q => (lists l j).toNat ≤ q.toNat ∧
    q.toNat < (lists l j).toNat + 72 * capacity l j ∧
    (j ≠ H.active ∨ (q.toNat < (lists l j).toNat + 32 * n ∨
      (lists l j).toNat + 32 * capacity l j ≤ q.toNat))
  have hl := limit_nat (l := l) hjc
  refine Chain.keep_on c G ?_ ?_ ?_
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
    have nx : (alignToDword q).toNat ≠ (addr H.active).toNat := by rw [x,al]; omega
    by_cases e : j = H.active
    · have tn : tw = none := by rcases ne with h|h; exact absurd e h; exact h
      subst e
      rcases sep with h|h; exact absurd rfl h
      refine a.keepAt st hn _ (by omega) nx ?_ (fun i e => by rw [tn] at e; cases e)
      rcases h with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases Nat.lt_or_gt_of_ne e with lt|gt
      · have := lists_before (l := l) lt (by omega)
        refine a.keepAt st hn _ (by omega) nx (.inl (by omega)) (fun i e => by have := tl i e; omega)
      · have := lists_before (l := l) gt (by omega)
        have stepA := list_step (l := l) (j := H.active) (by omega)
        refine a.keepAt st hn _ (by omega) nx (.inr (by omega)) (fun i e => by have := tl i e; omega)


theorem TipAt.rec_keep0 (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i ∨ (0 : ℕ) ≠ 24)) :
    t.getMem (recAddr l j k) = s.getMem (recAddr l j k) := by
  have z : recAddr l j k + (0 : Word) = recAddr l j k := by simp
  have := a.rec_keep st hn lo2 hj hk 0 (by decide) ne
  rwa [z] at this

/-- An old record of any frame other than a twin of the active frame. -/
theorem TipAt.rec_plain (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) {x : Rec} (r : RecAt s (recAddr l j k) x)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i)) :
    RecAt t (recAddr l j k) x := by
  have ne' (off : ℕ) : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i ∨ off ≠ 24) := by
    rcases ne with h|⟨h1,h2,h3⟩
    · exact .inl h
    · exact .inr ⟨h1,h2,fun i e => .inl (h3 i e)⟩
  exact r.transfer (rec_span hj hk).1 (a.rec_keep0 st hn lo2 hj hk (ne' 0))
    (a.rec_keep st hn lo2 hj hk 8 (by decide) (ne' 8))
    (a.rec_keep st hn lo2 hj hk 16 (by decide) (ne' 16))
    (a.rec_keep st hn lo2 hj hk 24 (by decide) (ne' 24))

theorem TipAt.rec_twin (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) {i : ℕ} (e : tw = some i) {x : Rec}
    (r : RecAt s (recAddr l H.active i) x) : RecAt t (recAddr l H.active i) x.flagged := by
  have hA := a.here.active.2
  have il := st.twin_lt e
  have room := a.room
  have hk : i < capacity l H.active := by omega
  have ne' (off : ℕ) (h : off ≠ 24) :
      H.active ≠ H.active ∨ (H.active = H.active ∧ i < n ∧ ∀ i', tw = some i' → i ≠ i' ∨ off ≠ 24) :=
    .inr ⟨rfl,il,fun _ _ => .inr h⟩
  have tw24 := st.twin i e
  rw [a.old] at tw24
  exact r.flag (rec_span hA hk).1 (a.rec_keep0 st hn a.two hA hk (ne' 0 (by decide)))
    (a.rec_keep st hn a.two hA hk 8 (by decide) (ne' 8 (by decide)))
    (a.rec_keep st hn a.two hA hk 16 (by decide) (ne' 16 (by decide))) tw24


/-- The new record. -/
theorem TipAt.new_rec (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) :
    RecAt t (recAddr l H.active n) (tipRec l v lk lab (if tw.isSome then 1 else 0)) := by
  have hA := a.here.active.2
  have room := a.room
  have S : TopHash.slot s = recAddr l H.active n := by rw [a.here.slot a.two,hn]
  have al : (recAddr l H.active n).toNat % 8 = 0 := (rec_span hA (by omega)).1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← S]; exact st.lo
  · rw [← S]; exact st.hi
  · rw [w32_at al t 16 16 0 (by decide) (by decide),← S]; exact st.left
  · rw [w32_at al t 20 16 1 (by decide) (by decide),← S]; exact st.right
  · rw [w32_at al t 24 24 0 (by decide) (by decide),← S]; exact st.label
  · rw [w32_at al t 28 24 1 (by decide) (by decide),← S]; exact st.newFlag

theorem tipFrame_length (l : Layer) (H : Heap) (v : BitVec 256) (tw : Option ℕ) :
    (tipFrame l H v tw).recs.length = H.top.recs.length + 1 := by
  cases tw <;> simp [tipFrame]

/-- The new heap is realized after the tip. -/
theorem TipAt.transfer (a : TipAt l I H s) (st : TipExit l s t v n lk lab tw)
    (hn : n = H.top.recs.length) (hlk : lk = (w n).truncate 32) (hlab : lab = tipLabel l H v) :
    Realizes l I (H.tipped l v tw) t := by
  have hA := a.here.active.2
  have room := a.room
  have d4 := a.four
  have upd (j : ℕ) : (H.tipped l v tw).frame j =
      if j = H.active then tipFrame l H v tw else H.frame j := by
    simp only [Heap.tipped,Function.update_apply]
  refine ⟨fun j lo hj => a.static st hn lo hj,?_,?_,?_,?_,?_,?_,?_,?_,?_,a.regs st⟩
  · intro j lo hj
    rw [upd]
    split_ifs with e
    · subst e
      rw [tipFrame_length,← hn]
      exact a.finish_active st hn
    · exact (a.finish_other st hn hj e).trans (a.here.real.finish j lo hj)
  · intro j lo hj
    rw [upd,a.word24 st hn hj 24 (by decide),a.here.real.step j lo hj]
    split_ifs with e
    · subst e; rfl
    · rfl
  · intro j lo hj
    rw [upd,a.word24 st hn hj 28 (by decide),a.here.real.cur j lo hj]
    split_ifs with e
    · subst e; rfl
    · rfl
  · intro j lo hj
    rw [upd]
    split_ifs with e
    · subst e; rw [tipFrame_length]; omega
    · exact a.here.real.room j lo hj
  · rw [upd,if_neg (by omega)]; exact a.here.real.root
  · intro j lo hj k hk
    rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk]
    rw [upd] at hk ⊢
    by_cases e : j = H.active
    · subst e
      rw [if_pos rfl] at hk ⊢
      rw [tipFrame_length] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt|eq
      · have r := a.here.real.recs H.active lo hj k lt
        have cap : k < capacity l H.active := by omega
        have g : (H.frame H.active).recs.get ⟨k,lt⟩ = H.top.recs[k] := rfl
        rw [g] at r
        cases tw with
        | none =>
          have : (tipFrame l H v none).recs.getD k ⟨0,0,0,0,0,0⟩ = H.top.recs[k] := by
            simp only [tipFrame]
            rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left lt]
          rw [this]
          exact a.rec_plain st hn lo hj cap r (.inr ⟨rfl,by omega,fun _ e => by cases e⟩)
        | some i =>
          have len : (H.top.recs.set i (H.top.recs.getD i ⟨0,0,0,0,0,0⟩).flagged).length =
              H.top.recs.length := List.length_set ..
          have : (tipFrame l H v (some i)).recs.getD k ⟨0,0,0,0,0,0⟩ =
              if i = k then (H.top.recs.getD i ⟨0,0,0,0,0,0⟩).flagged else H.top.recs[k] := by
            simp only [tipFrame]
            rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left (by rw [len]; exact lt),
              List.getElem_set]
          rw [this]
          split_ifs with ki
          · subst ki
            rw [List.getD_eq_getElem _ _ lt]
            exact a.rec_twin st hn rfl r
          · exact a.rec_plain st hn lo hj cap r
              (.inr ⟨rfl,by omega,fun i' e => by cases e; exact fun h => ki h.symm⟩)
      · have : (tipFrame l H v tw).recs.getD k ⟨0,0,0,0,0,0⟩ =
            tipRec l v ((w H.top.recs.length).truncate 32) (tipLabel l H v) (if tw.isSome then 1 else 0) := by
          subst eq
          cases tw <;> simp [tipFrame]
        rw [this]
        have := a.new_rec st hn
        rw [hlk,hlab,hn] at this
        rw [eq]
        exact this
    · rw [if_neg e] at hk ⊢
      have room' := a.here.real.room j lo hj
      have r := a.here.real.recs j lo hj k hk
      rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk] at r
      exact a.rec_plain st hn lo hj (by omega) r (.inl e)
  · intro j hj b hb
    have ne : j ≠ H.active := by omega
    rw [upd,if_neg ne]
    obtain ⟨d,c⟩ := a.here.real.chains j hj b hb
    exact ⟨d,a.chains st hn hj (.inl ne) hb c⟩
  · intro f hf k hk
    exact (a.source_keep st hn hf hk).trans (a.here.real.triples f hf k hk)
  · exact st.tree.trans a.here.real.tree


/-- The tip, logical side: the exit realizes `H.tipped` with the twin found by `firstTwin`, at the
resume word. -/
theorem TipAt.resume (a : TipAt l I H s)
    (st : TipExit l s t v H.top.recs.length ((TopHash.nonce s).truncate 32)
      ((TopHash.residue (TopHash.modulus s) (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.middle l v)).truncate 32) tw)
    (first : SignerLog.Scan.PathWindow.TipStore.TipTwin l s v H.top.recs.length tw)
    (pc : t.pc = loc (seekPC l) 18) :
    tw = firstTwin H.top.recs (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.high l v) ∧
      AtResume l I (H.tipped l v tw) t H.top.recs.length := by
  have lk : (TopHash.nonce s).truncate 32 = (w H.top.recs.length).truncate 32 := by rw [a.nonce]
  have lab : (TopHash.residue (TopHash.modulus s) (v.extractLsb' 0 64)
      (Signer.Scan.Attached.Route.LowerCall.Tip.middle l v)).truncate 32 = tipLabel l H v := by
    rw [a.here.modulus a.two a.pmod]; rfl
  refine ⟨a.twin_eq first,a.transfer st rfl lk lab,pc,⟨a.two,a.here.active.2⟩,
    st.x4.trans a.here.frame,?_,?_⟩
  · rw [st.record,a.here.slot a.two]; rfl
  · rw [st.cursor,a.here.slot a.two]; rfl
end Transfer

theorem remaining_tipped (ha : 2 ≤ H.active) (hc : H.active < count l)
    (room : H.top.recs.length < capacity l H.active) {v : BitVec 256} {tw : Option ℕ} :
    remaining l (H.tipped l v tw) + 1 = remaining l H := by
  have self : (H.tipped l v tw).frame H.active = tipFrame l H v tw := by
    simp [Heap.tipped]
  refine remaining_insert ha hc room (fun j e => ?_) ?_ ?_
  · simp only [Heap.tipped,Function.update_apply,if_neg e]
  · rw [self,tipFrame_length]; rfl
  · rw [self]; rfl

namespace Traverse
variable {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

/-- The `tip` rule of `Rules`, given the ledger invariant for a tip. -/
theorem tip_step
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (re : Real l I Offer Inv ⟨H,.tip,L⟩ s) : Step l I h Offer Inv ⟨H,.tip,L⟩ s := by
  obtain ⟨⟨here,pc,c⟩,inv,sh⟩ := re
  have a := TipAt.of_case here pc c
  have r := a.ready
  obtain ⟨t,z,k,tw,pre,trace,cost,zpc,d,st0,sl,stored,twin⟩ :=
    SignerLog.Scan.PathWindow.tip_run h r
  have md := (r.space.move d.frame).2.2
  have ex := exit_of r d st0 sl md stored
  have tw' := twin_of r d st0 twin
  obtain ⟨_,res⟩ := a.resume ex tw' zpc
  have hA := a.here.active.2
  refine ⟨⟨H.tipped l (Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) tw,.resume H.top.recs.length,
    L.add (body (7 * H.top.recs.length))⟩,z,k,_,?_,⟨res,tipInv H L _ tw inv,
      sh.insert_update a.two (tipFrame_length l H _ tw) rfl rfl
        (fun e => absurd e (by have := a.tip; have := count_four l; omega))⟩,pre,trace,?_⟩
  · have := remaining_tipped (l := l) (H := H)
      (v := Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) (tw := tw) a.two hA a.room
    exact lex3_fst (show remaining l (H.tipped l (Signer.Scan.Attached.Route.LowerCall.Tip.Draw.answer l h s) tw) <
      remaining l H by omega)
  · have ds : Signer.Scan.Attached.Route.LowerCall.Tip.drawSteps l ≤ 60 := by
      cases l <;> decide
    have cost' : k ≤ Signer.Scan.Attached.Route.LowerCall.Tip.drawSteps l + (7 * H.top.recs.length + 30) := cost
    rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; omega

end Traverse
end Alias29.U2752.LogHeap.Logical
