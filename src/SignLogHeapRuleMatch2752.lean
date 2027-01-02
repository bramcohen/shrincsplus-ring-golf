import SignLogHeapStepFrame2752
import SignLogHeapRuleSeek2752
import OwnerMatchedScan2752
import OwnerMatched2752

/-!
Phase rule 5 of the paid traversal, nonroot part: the matched pair at a join below the root
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Transition proof and termination",
item 5; cost plan `docs/reduction/TraversalCostPlan2752.md`, H6).

This module gives the logical side of the existing machine lemma
`SignerLog.Scan.PathWindow.nonroot` (one pair query, at most `7n+51` steps, `OwnerMatched.Inserted`).

* `MatchAt l I H s li ri`: the state at the matched word of the active join `a` (`2 ≤ a`), with
  x17 and x18 on slot `li` of the left child `2a` and slot `ri` of the right child `2a+1`. The
  entry lemmas hold at every depth below the root; the twin rule `MatchAt.resume` takes `4 ≤ a`
  (parent not the root), and the root children (`a = 2, 3`) continue with the indexed append of
  `SignLogHeapRuleAppend2752`.
* `MatchAt.ready` and `MatchAt.table` give the machine preconditions `PairReady` and
  `HT3.Matched.Table s n m`, where `n` is the occupancy of `a` and `m` the modulus of the parent
  `a/2`.
* `MatchAt.request` shows the one query is `pairQuery l I H li ri`, a function of the inputs and
  the logical heap only.

* `Stored s t v n m tw` is the machine exit of the match as a plain memory and register
  specification: registers outside `x1 :: HT3.Matched.changed` kept (on the installed image the
  append word is a helper call, which sets x1), END advanced by 32, the new record (`HT3.Matched.Record`), the flag of the new
  record, a twin `tw` below `n` whose +24 dword is `TopTwins.flag` of its old value,
  every other dword at or above 0x2060 kept apart from the active frame's first dword, the new
  slot and the twin cell, and the tree word kept.
* `MatchAt.resume`: from `Stored` and `TwinSpec` (`tw` is the first equal earlier slot), the logical successor `H.matched l li ri v tw` is realized at
  the resume word (`AtResume`), and `tw = firstTwin H.top.recs lo hi`, so the successor is a
  function of `H`, the operand slots and the reply `v`.

The machine side, deriving `Stored` and the step bound `7n+55` from
`SignerLog.Scan.PathWindow.Matched.nonroot_new`, is a separate module. There are no hypotheses beyond
`MatchAt`, `Stored` and `TwinSpec`. All facts about `s` are read from `Realizes`.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base seekPC)
open TopSeek (Span loc)
open Uniform2752.JoinLabel (Fits divisor)
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState} {j k li ri m : ℕ}

/-- A 32-bit read at an offset from an 8-aligned base. -/
theorem w32 {p : Word} (al : p.toNat % 8 = 0) (s : MachineState) (off : Word) :
    s.getWord32 (p + off) = extractWord32 (s.getMem (p + alignToDword off)) (byteOffset off / 4) := by
  rw [WordMem.getWord32_eq,(aligned_add p off al).1,(aligned_add p off al).2]

theorem w32_lo {p : Word} (al : p.toNat % 8 = 0) (s : MachineState) :
    s.getWord32 p = extractWord32 (s.getMem p) 0 := by
  have z : p + (0 : Word) = p := by simp
  have := w32 al s 0
  rw [z,show alignToDword (0 : Word) = 0 by decide,z,
    show byteOffset (0 : Word) / 4 = 0 by decide] at this
  exact this

theorem w32_hi {p : Word} (al : p.toNat % 8 = 0) (s : MachineState) :
    s.getWord32 (p + 4) = extractWord32 (s.getMem p) 1 := by
  have z : p + (0 : Word) = p := by simp
  rw [w32 al s 4,show alignToDword (4 : Word) = 0 by decide,z,
    show byteOffset (4 : Word) / 4 = 1 by decide]

/-- The matched word of the lower seek window. -/
def matchedPC (l : Layer) : Word := loc (seekPC l) (LowerSeek.matchedIndex (seekPC l))

/-- The left child of the active join. -/
def Heap.lc (H : Heap) : ℕ := 2 * H.active

/-- The left and right operands of a nonroot match. -/
def Heap.leftRec (H : Heap) (li : ℕ) : Rec := (H.frame H.lc).recs.getD li ⟨0,0,0,0,0,0⟩
def Heap.rightRec (H : Heap) (ri : ℕ) : Rec := (H.frame (H.lc+1)).recs.getD ri ⟨0,0,0,0,0,0⟩

/-- The state at the matched word of a join below the root. -/
structure MatchAt (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) (li ri : ℕ) : Prop where
  here : Here l I H s
  pc : s.pc = matchedPC l
  deep : 2 ≤ H.active
  join : H.active < count l / 2
  room : H.top.recs.length < capacity l H.active
  hli : li < (H.frame H.lc).recs.length
  hri : ri < (H.frame (H.lc+1)).recs.length
  left : s.getReg .x17 = recAddr l H.lc li
  right : s.getReg .x18 = recAddr l (H.lc+1) ri

/-- The one query of a nonroot match: header, tree, both payloads, two zero words. -/
def pairWord (l : Layer) (I : Inputs) (H : Heap) (li ri : ℕ) : ℕ → Word
  | 0 => LowerFrames.header l H.active (LowerFrames.origin l H.active) (LowerFrames.level l H.active)
  | 1 => I.tree
  | 2 => (H.leftRec li).lo
  | 3 => (H.leftRec li).hi
  | 4 => (H.rightRec ri).lo
  | 5 => (H.rightRec ri).hi
  | _ => 0

def pairQuery (l : Layer) (I : Inputs) (H : Heap) (li ri : ℕ) : Query :=
  TopHash.packet (pairWord l I H li ri)

theorem lists_align (hj : j ≤ count l) : (lists l j).toNat % 8 = 0 := (list_span hj).2.2

theorem lists_fit (hj : j < count l) : (lists l j).toNat + 72 * capacity l j ≤ 0xfcf000 := by
  rw [← list_step hj]
  exact (list_span (show j+1 ≤ count l by omega)).2.1

theorem rec_toNat (hj : j < count l) (hk : k ≤ capacity l j) :
    (recAddr l j k).toNat = (lists l j).toNat + 32 * k := by
  have := lists_fit hj
  rw [recAddr,BitVec.toNat_add,w,BitVec.toNat_ofNat]
  omega

theorem rec_span (hj : j < count l) (hk : k < capacity l j) : Span (recAddr l j k) 32 := by
  have := lists_fit hj
  have a := lists_align (Nat.le_of_lt hj)
  refine ⟨?_,?_⟩ <;> rw [rec_toNat hj (Nat.le_of_lt hk)] <;> (try unfold MEMORY_BYTES) <;> omega

/-- The hash-side span: above the packet and reply words. -/
theorem hspan {p : Word} {n : ℕ} (h : Span p n) (lo : 0x2060 ≤ p.toNat) (le : m ≤ n) :
    TopHash.Span p m :=
  ⟨lo,by have := h.2; omega,h.1⟩

theorem MatchAt.active (a : MatchAt l I H s li ri) : 1 ≤ H.active ∧ H.active < count l :=
  a.here.active

theorem MatchAt.lc_lt (a : MatchAt l I H s li ri) : H.lc + 1 < count l := by
  have := a.join; unfold Heap.lc; omega

theorem MatchAt.left_span (a : MatchAt l I H s li ri) : Span (s.getReg .x17) 32 := by
  have := a.here.real.room H.lc (by have := a.deep; unfold Heap.lc; omega) (by have := a.lc_lt; omega)
  rw [a.left]; exact rec_span (by have := a.lc_lt; omega) (by have := a.hli; omega)

theorem MatchAt.right_span (a : MatchAt l I H s li ri) : Span (s.getReg .x18) 32 := by
  have := a.here.real.room (H.lc+1) (by have := a.deep; unfold Heap.lc; omega) a.lc_lt
  rw [a.right]; exact rec_span a.lc_lt (by have := a.hri; omega)

theorem lists_low (hj : j ≤ count l) : 0xc0000 ≤ (lists l j).toNat := (list_span hj).1

theorem MatchAt.left_low (a : MatchAt l I H s li ri) : 0x2060 ≤ (s.getReg .x17).toNat := by
  have := a.here.real.room H.lc (by have := a.deep; unfold Heap.lc; omega) (by have := a.lc_lt; omega)
  have := lists_low (l := l) (j := H.lc) (by have := a.lc_lt; omega)
  rw [a.left,rec_toNat (by have := a.lc_lt; omega) (by have := a.hli; omega)]; omega

theorem MatchAt.right_low (a : MatchAt l I H s li ri) : 0x2060 ≤ (s.getReg .x18).toNat := by
  have := a.here.real.room (H.lc+1) (by have := a.deep; unfold Heap.lc; omega) a.lc_lt
  have := lists_low (l := l) (j := H.lc+1) (by have := a.lc_lt; omega)
  rw [a.right,rec_toNat a.lc_lt (by have := a.hri; omega)]; omega

theorem MatchAt.nonroot (a : MatchAt l I H s li ri) : s.getReg .x4 ≠ s.getReg .x6 := by
  intro e
  have := (a.here.root).1 (by rw [TopSeek.root,e,beq_self_eq_true])
  have := a.deep
  omega

theorem MatchAt.ready (a : MatchAt l I H s li ri) : TopHash.PairReady s :=
  { mode := a.here.real.regs.mode
    src := a.here.real.regs.packet
    bytes := a.here.real.regs.size
    dst := a.here.real.regs.output
    radix := a.here.real.regs.radix
    nonroot := a.nonroot
    nodeFrame := hspan a.here.span (by rw [a.here.frame,addr_lt a.active.2]; omega) le_rfl
    left := hspan a.left_span a.left_low (by decide)
    right := hspan a.right_span a.right_low (by decide) }

/-- Every positive modulus of the schedule fits the label arithmetic. -/
theorem fits_of_pos (pos : LogHeap.modulus l j ≠ 0) : Fits (LogHeap.modulus l j) := by
  have mem : LogHeap.modulus l j ∈ [0,1,8,16,17,32,78,90,120,124,128,131,256,512] := by
    cases l <;> simp only [LogHeap.modulus,LogHeap.schedule] <;> split_ifs <;> simp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e] at pos ⊢ <;>
    first | exact absurd rfl pos | (unfold Fits; decide)

theorem Here.al (a : Here l I H s) : (s.getReg .x4).toNat % 8 = 0 := a.span.1

theorem Here.static (a : Here l I H s) : Static l H.active s :=
  a.real.static _ a.active.1 a.active.2

/-- END of the active frame. -/
theorem Here.slot (a : Here l I H s) (two : 2 ≤ H.active) :
    TopHash.slot s = recAddr l H.active H.top.recs.length := by
  have hj := a.active.2
  have room := a.real.room _ two hj
  have fin := a.real.finish _ a.active.1 hj
  rw [← a.frame,w32_hi a.al] at fin
  rw [TopHash.slot,fin]
  exact ze_trunc _ (by have := lists_fit hj; rw [rec_toNat hj room]; omega)

theorem Here.start (a : Here l I H s) : TopHash.start s = lists l H.active := by
  have hj := a.active.2
  have st := a.static.start
  have z : addr H.active + (0 : Word) = addr H.active := by simp
  rw [z,← a.frame,w32_lo a.al] at st
  rw [TopHash.start,st]
  exact ze_trunc _ (by have := lists_fit hj; omega)

private theorem parent_nat (hj : j < 1984) :
    (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000 : Word).toNat = 0x92000 + 64 * (j / 2) := by
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,w,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  change ((j / 2^1) * 2^6 % 2^64 + 0x92000) % 2^64 = _
  omega

theorem Here.parent (a : Here l I H s) : TopHash.parent s = addr (H.active / 2) := by
  have hj := a.active.2
  have := LowerFrames.count_le l
  have pa := a.static.parent
  rw [← a.frame,w32 a.al s 20,show alignToDword (20 : Word) = 16 by decide,
    show byteOffset (20 : Word) / 4 = 1 by decide] at pa
  rw [TopHash.parent,pa]
  apply BitVec.eq_of_toNat_eq
  rw [addr_lt (l := l) (by omega)]
  have e := parent_nat (j := H.active) (by omega)
  rw [ze_trunc _ (by rw [e]; omega),e]

/-- MODULUS of the parent frame. -/
theorem Here.modulus (a : Here l I H s) (two : 2 ≤ H.active)
    (pos : LogHeap.modulus l (H.active / 2) ≠ 0) :
    TopHash.modulus s = divisor (LogHeap.modulus l (H.active / 2)) := by
  have hj := a.active.2
  have pj : 1 ≤ H.active / 2 ∧ H.active / 2 < count l := by omega
  have md := (a.real.static _ pj.1 pj.2).modulus
  have al : (addr (H.active/2)).toNat % 8 = 0 := (addr_span pj.2).1
  rw [w32 al s 12,show alignToDword (12 : Word) = 8 by decide,
    show byteOffset (12 : Word) / 4 = 1 by decide] at md
  have small : LogHeap.modulus l (H.active / 2) ≤ 2^19 := (fits_of_pos pos).2.1
  rw [TopHash.modulus,a.parent,md,ze_trunc _ (by rw [w,BitVec.toNat_ofNat]; omega)]
  rfl

theorem MatchAt.two (a : MatchAt l I H s li ri) : 2 ≤ H.active := a.deep

theorem MatchAt.pmod (a : MatchAt l I H s li ri) : LogHeap.modulus l (H.active / 2) ≠ 0 := by
  intro e
  have t := (LogHeap.tip_test l (H.active / 2)).1 (by rw [e]; rfl)
  have := a.join
  have := a.deep
  omega

theorem MatchAt.table (a : MatchAt l I H s li ri) :
    HT3.Matched.Table s H.top.recs.length (LogHeap.modulus l (H.active / 2)) := by
  have hj := a.here.active.2
  have := LowerFrames.count_le l
  have two := a.two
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
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,fits_of_pos a.pmod,a.here.modulus two a.pmod⟩
  · exact hspan a.here.span (by rw [frame,x4]; omega) le_rfl
  · rw [a.here.parent]; exact hspan (addr_span pj) (by rw [p4]; omega) le_rfl
  · rw [a.here.slot two]; exact hspan (rec_span hj room) (by rw [← a.here.slot two]; omega) le_rfl
  · rw [frame,x4,slotN]; omega
  · rw [a.here.parent,p4,slotN]; omega
  · rw [frame,x4,a.here.start]; omega
  · rw [a.here.start]; exact al
  · rw [a.here.start,slotN]

theorem MatchAt.leftAt (a : MatchAt l I H s li ri) :
    RecAt s (s.getReg .x17) (H.leftRec li) := by
  have lt := a.lc_lt
  have r := a.here.real.recs H.lc (by have := a.deep; unfold Heap.lc; omega) (by omega) li a.hli
  rw [a.left,Heap.leftRec,List.getD_eq_getElem _ _ a.hli]
  exact r

theorem MatchAt.rightAt (a : MatchAt l I H s li ri) :
    RecAt s (s.getReg .x18) (H.rightRec ri) := by
  have r := a.here.real.recs (H.lc+1) (by have := a.deep; unfold Heap.lc; omega) a.lc_lt ri a.hri
  rw [a.right,Heap.rightRec,List.getD_eq_getElem _ _ a.hri]
  exact r

theorem MatchAt.words (a : MatchAt l I H s li ri) :
    TopHash.pairWords s = pairWord l I H li ri := by
  funext n
  match n with
  | 0 => rw [TopHash.pairWords,pairWord,TopHash.header,a.here.frame]; exact a.here.static.header
  | 1 => exact a.here.real.tree
  | 2 => exact a.leftAt.lo
  | 3 => exact a.leftAt.hi
  | 4 => exact a.rightAt.lo
  | 5 => exact a.rightAt.hi
  | k+6 => rfl

/-- The one query of the match is a function of the inputs and the logical heap. -/
theorem MatchAt.request (a : MatchAt l I H s li ri) :
    OwnerMatched.request s = pairQuery l I H li ri := by
  rw [OwnerMatched.request,pairQuery,a.words]

/-! ### The exit side -/

/-- A 32-bit read is kept when its dword is kept. -/
theorem w32_keep {p : Word} (al : p.toNat % 8 = 0) (off : Word)
    (h : t.getMem (p + alignToDword off) = s.getMem (p + alignToDword off)) :
    t.getWord32 (p + off) = s.getWord32 (p + off) := by
  rw [w32 al t,w32 al s,h]

/-- The dword offsets of a frame other than its first (START, END). -/
def frameDwords : List Word := [8,16,24,32,40,48,56]

theorem Static.transfer (st : Static l j s) (al : (addr j).toNat % 8 = 0)
    (keep : ∀ off ∈ frameDwords, t.getMem (addr j + off) = s.getMem (addr j + off))
    (first : extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0) :
    Static l j t := by
  have z : addr j + (0 : Word) = addr j := by simp
  have k (off d : Word) (e : alignToDword off = d) (m : d ∈ frameDwords) :
      t.getWord32 (addr j + off) = s.getWord32 (addr j + off) :=
    w32_keep al off (by rw [e]; exact keep d m)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← st.start,z,w32_lo al,w32_lo al,first]
  · rw [← st.limit]; exact k 8 8 (by decide) (by simp [frameDwords])
  · rw [← st.modulus]; exact k 12 8 (by decide) (by simp [frameDwords])
  · rw [← st.left]; exact k 16 16 (by decide) (by simp [frameDwords])
  · rw [← st.parent]; exact k 20 16 (by decide) (by simp [frameDwords])
  · rw [← st.header]; exact keep 32 (by simp [frameDwords])
  · intro tip; rw [← st.triple tip]; exact k 40 40 (by decide) (by simp [frameDwords])
  · rw [← st.out]; exact k 48 48 (by decide) (by simp [frameDwords])
  · rw [← st.used]; exact k 52 48 (by decide) (by simp [frameDwords])
  · rw [← st.stop]; exact k 56 56 (by decide) (by simp [frameDwords])

/-- A bucket chain survives any step that keeps the dwords of the cells it reads. -/
theorem Chain.keep_on {a d : Word} {xs : List Word} (c : LogHeads.Append.Chain s a xs d)
    (G : Word → Prop) (ga : G a) (gx : ∀ p ∈ xs, G (p + 28))
    (keep : ∀ q, G q → t.getMem (alignToDword q) = s.getMem (alignToDword q)) :
    LogHeads.Append.Chain t a xs d := by
  induction c with
  | nil valid zero =>
    refine .nil valid ?_
    rw [← zero,LogHeads.Append.pointer,LogHeads.Append.pointer,WordMem.getWord32_eq,
      WordMem.getWord32_eq,keep _ ga]
  | cons valid read node _ ih =>
    refine .cons valid ?_ node (ih (gx _ (List.mem_cons_self ..)) (fun q m => gx q (List.mem_cons_of_mem _ m)))
    rw [← read,LogHeads.Append.pointer,LogHeads.Append.pointer,WordMem.getWord32_eq,
      WordMem.getWord32_eq,keep _ ga]

/-- The first earlier record with the same two limbs. -/
def firstTwin (rs : List Rec) (lo hi : Word) : Option ℕ :=
  rs.findIdx? fun r => r.lo == lo && r.hi == hi

def Rec.flagged (r : Rec) : Rec := { r with link := 1 }

/-- The new record of a nonroot match with reply `v` and parent modulus `m`. -/
def pairRec (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) (m : ℕ) (flag : BitVec 32) : Rec :=
  ⟨v.extractLsb' 0 64,TopHash.high v,(recAddr l H.lc li).truncate 32,
    (recAddr l (H.lc+1) ri).truncate 32,BitVec.ofNat 32 (v.toNat % 2^120 % m),flag⟩

/-- The active frame after inserting `r` and flagging `tw`, if any. -/
def insertFrame (H : Heap) (tw : Option ℕ) (r : Rec) : Frame :=
  let rs := H.top.recs
  let rs' := match tw with
    | none => rs
    | some i => rs.set i (rs.getD i ⟨0,0,0,0,0,0⟩).flagged
  ⟨rs' ++ [r],H.top.step,H.top.cur⟩

/-- The heap after inserting `r` into the active frame. -/
def Heap.inserted (H : Heap) (tw : Option ℕ) (r : Rec) : Heap :=
  { frame := Function.update H.frame H.active (insertFrame H tw r)
    active := H.active
    veto := H.veto || tw.isSome }

/-- The active frame after the match: the twin, if any, is flagged and the new record is
appended. -/
def matchedFrame (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) (tw : Option ℕ) : Frame :=
  let rs := H.top.recs
  let rs' := match tw with
    | none => rs
    | some i => rs.set i (rs.getD i ⟨0,0,0,0,0,0⟩).flagged
  ⟨rs' ++ [pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) (if tw.isSome then 1 else 0)],
    H.top.step,H.top.cur⟩

/-- The heap after a nonroot match. -/
def Heap.matched (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) (tw : Option ℕ) : Heap :=
  { frame := Function.update H.frame H.active (matchedFrame l H li ri v tw)
    active := H.active
    veto := H.veto || tw.isSome }

/-- Common entry context for a nonroot insertion (match or tip). -/
structure InsertCtx (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  here : Here l I H s
  two : 2 ≤ H.active
  room : H.top.recs.length < capacity l H.active

/-- Common machine exit invariant for a nonroot insertion (match or tip). -/
structure InsertExit (s t : MachineState) (n : ℕ) (tw : Option ℕ) : Prop where
  regs : RegsPreserved (.x1 :: HT3.Matched.changed) s t
  veto : t.getReg .x26 = if tw.isSome then 1 else s.getReg .x26
  startEq : TopHash.start t = TopHash.start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  twinLt : ∀ i, tw = some i → i < n
  twin : ∀ i, tw = some i →
    t.getMem (HT3.Matched.old s i + 24) = TopTwins.flag (s.getMem (HT3.Matched.old s i + 24))
  keepAway : ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) → z ≠ s.getReg .x4 →
    (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) →
    (∀ i, tw = some i → z ≠ HT3.Matched.old s i + 24) → t.getMem z = s.getMem z
  tree : t.getMem 0x2008 = s.getMem 0x2008

theorem MatchAt.toInsertCtx (a : MatchAt l I H s li ri) : InsertCtx l I H s :=
  ⟨a.here,a.deep,a.room⟩

theorem InsertCtx.old (c : InsertCtx l I H s) (i : ℕ) :
    HT3.Matched.old s i = recAddr l H.active i := by
  rw [HT3.Matched.old,c.here.start]; rfl

theorem firstTwin_eq {rs : List Rec} {lo hi : Word} {eqp : ℕ → Prop} {tw : Option ℕ}
    (heq : ∀ {i} (_ : i < rs.length), eqp i ↔ (rs[i].lo = lo ∧ rs[i].hi = hi))
    (first : match tw with
      | none => ∀ i < rs.length, ¬ eqp i
      | some i => i < rs.length ∧ (∀ j < i, ¬ eqp j) ∧ eqp i) :
    tw = firstTwin rs lo hi := by
  cases tw with
  | none =>
    symm
    rw [firstTwin,List.findIdx?_eq_none_iff]
    intro r mem
    obtain ⟨i,hi',e⟩ := List.getElem_of_mem mem
    have := first i hi'
    rw [heq hi',e] at this
    simpa [Bool.and_eq_true,beq_iff_eq] using this
  | some i =>
    obtain ⟨hi',before,hit⟩ := first
    symm
    rw [firstTwin,List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi',?_,?_⟩
    · have := (heq hi').1 hit
      simp [this.1,this.2]
    · intro j hj
      have := before j hj
      rw [heq (by omega)] at this
      simpa [Bool.and_eq_true,beq_iff_eq] using this

/-- `tw` is the first earlier slot whose limbs equal the reply, or none. -/
def TwinSpec (s : MachineState) (v : BitVec 256) (n : ℕ) : Option ℕ → Prop
  | none => ∀ i < n, ¬ HT3.Matched.equal s v i
  | some i => i < n ∧ (∀ j < i, ¬ HT3.Matched.equal s v j) ∧ HT3.Matched.equal s v i

/-- What the machine leaves after a nonroot match, with `tw` the twin found. -/
structure Stored (s t : MachineState) (v : BitVec 256) (n m : ℕ) (tw : Option ℕ) : Prop where
  regs : RegsPreserved (.x1 :: HT3.Matched.changed) s t
  veto : t.getReg .x26 = if tw.isSome then 1 else s.getReg .x26
  startEq : TopHash.start t = TopHash.start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  record : HT3.Matched.Record s t v m
  newFlag : extractWord32 (t.getMem (TopHash.slot s + 24)) 1 = if tw.isSome then 1 else 0
  twinLt : ∀ i, tw = some i → i < n
  twin : ∀ i, tw = some i →
    t.getMem (HT3.Matched.old s i + 24) = TopTwins.flag (s.getMem (HT3.Matched.old s i + 24))
  keepAway : ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) → z ≠ s.getReg .x4 →
    (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ z.toNat) →
    (∀ i, tw = some i → z ≠ HT3.Matched.old s i + 24) → t.getMem z = s.getMem z
  tree : t.getMem 0x2008 = s.getMem 0x2008

theorem Stored.toInsertExit {v : BitVec 256} {n m : ℕ} {tw : Option ℕ}
    (st : Stored s t v n m tw) : InsertExit s t n tw :=
  ⟨st.regs,st.veto,st.startEq,st.endEq,st.twinLt,st.twin,st.keepAway,st.tree⟩

theorem MatchAt.old (a : MatchAt l I H s li ri) (i : ℕ) :
    HT3.Matched.old s i = recAddr l H.active i := a.toInsertCtx.old i

theorem MatchAt.equal_iff (a : MatchAt l I H s li ri) {v : BitVec 256} {i : ℕ}
    (hi : i < H.top.recs.length) :
    HT3.Matched.equal s v i ↔
      ((H.top.recs[i]).lo = v.extractLsb' 0 64 ∧ (H.top.recs[i]).hi = TopHash.high v) := by
  have r := a.here.real.recs H.active a.two a.here.active.2 i hi
  rw [HT3.Matched.equal,a.old,r.lo,r.hi]
  rfl

theorem MatchAt.twin_eq (a : MatchAt l I H s li ri) {v : BitVec 256} {tw : Option ℕ}
    (first : TwinSpec s v H.top.recs.length tw) :
    tw = firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v) :=
  firstTwin_eq (fun hi => a.equal_iff hi) (by cases tw <;> exact first)

/-- List regions are laid out in frame order. -/
theorem lists_before {i k : ℕ} (lt : i < k) (hk : k ≤ count l) :
    (lists l i).toNat + 72 * capacity l i ≤ (lists l k).toNat := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [list_step (show k < count l by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with h|h
    · have := ih h (by omega); omega
    · subst h; omega

/-- The input triples lie below the frames. -/
theorem source_lt {f k : ℕ} (hf : f < leaves l) (hk : k < 9) : (source f k).toNat < 0x92000 := by
  have : leaves l ≤ 992 := by
    cases l <;> simp [leaves,choose]
  rw [source,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem source_ge {f k : ℕ} (hf : f < leaves l) (hk : k < 9) : 0x80000 ≤ (source f k).toNat := by
  have : leaves l ≤ 992 := by
    cases l <;> simp [leaves,choose]
  rw [source,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem frame_off {j : ℕ} {off : Word} (hj : j < count l) (ho : off.toNat < 64) :
    (addr j + off).toNat = 0x92000 + 64 * j + off.toNat := by
  have := LowerFrames.count_le l
  rw [BitVec.toNat_add,addr_lt hj]
  omega

theorem HeadFrame.row (hj : j < count l)
    (keep : ∀ q, q ≠ addr j + 24 → t.getMem q = s.getMem q) : HeadFrame s t := by
  intro q lo _ _
  apply keep
  rintro rfl
  have := LowerFrames.count_le l
  rw [frame_off hj (by decide),show (24 : Word).toNat = 24 from rfl] at lo
  omega

theorem Traverse.SearchKeep.row (hj : j < count l)
    (keep : ∀ q, q ≠ addr j + 24 → t.getMem q = s.getMem q) : Traverse.SearchKeep s t := by
  have := LowerFrames.count_le l
  have off := frame_off hj (off := 24) (by decide)
  rw [show (24 : Word).toNat = 24 from rfl] at off
  exact ⟨HeadFrame.row hj keep,Traverse.searchMemory_one (by omega) (by omega) keep⟩

theorem rec_off {j k : ℕ} {off : Word} (hj : j < count l) (hk : k < capacity l j) (ho : off.toNat < 32) :
    (recAddr l j k + off).toNat = (lists l j).toNat + 32 * k + off.toNat := by
  have := lists_fit hj
  rw [BitVec.toNat_add,rec_toNat hj (Nat.le_of_lt hk)]
  omega

theorem lists_ge_frames (hj : j ≤ count l) : 0xb1000 ≤ (lists l j).toNat := by
  have := lists_low (l := l) hj; omega

section Transfer
variable {v : BitVec 256} {n m : ℕ} {tw : Option ℕ}

theorem ze_inj {x y : BitVec 32} (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have e := congrArg BitVec.toNat h
  have := x.isLt
  have := y.isLt
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at e
  omega

theorem InsertExit.x4 {n : ℕ} {tw : Option ℕ} (st : InsertExit s t n tw) :
    t.getReg .x4 = s.getReg .x4 := st.regs .x4 (by decide)

theorem InsertExit.twin_lt {n : ℕ} {tw : Option ℕ} (st : InsertExit s t n tw) {i : ℕ}
    (e : tw = some i) : i < n := st.twinLt i e

theorem Stored.x4 (st : Stored s t v n m tw) : t.getReg .x4 = s.getReg .x4 :=
  st.toInsertExit.x4

theorem Stored.twin_lt (st : Stored s t v n m tw) {i : ℕ} (e : tw = some i) : i < n :=
  st.toInsertExit.twin_lt e

theorem InsertCtx.slotN (c : InsertCtx l I H s) :
    (TopHash.slot s).toNat = (lists l H.active).toNat + 32 * H.top.recs.length := by
  rw [c.here.slot c.two,rec_toNat c.here.active.2 (by have := c.room; omega)]

theorem MatchAt.slotN (a : MatchAt l I H s li ri) :
    (TopHash.slot s).toNat = (lists l H.active).toNat + 32 * H.top.recs.length :=
  a.toInsertCtx.slotN

theorem InsertCtx.keepAway (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z := by
  have room := c.room
  refine st.keepAway z lo (by rw [c.here.frame]; exact fun e => nx (congrArg BitVec.toNat e))
    (by rw [c.slotN,← hn]; exact out) (fun i e => ?_)
  have := st.twin_lt e
  rw [c.old]
  intro q
  apply nt i e
  rw [q,rec_off c.here.active.2 (by omega) (by decide)]
  rfl

/-- The basic keep rule, in terms of the logical layout. -/
theorem MatchAt.keepAway (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z :=
  a.toInsertCtx.keepAway st.toInsertExit hn z lo nx out nt

theorem InsertCtx.keepAt (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z :=
  c.keepAway st hn z (.inr lo) nx out nt

theorem MatchAt.keepAt (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) (z : Word) (lo : 0x2060 ≤ z.toNat)
    (nx : z.toNat ≠ (addr H.active).toNat)
    (out : z.toNat < (lists l H.active).toNat + 32 * n ∨
      (lists l H.active).toNat + 32 * n + 32 ≤ z.toNat)
    (nt : ∀ i, tw = some i → z.toNat ≠ (lists l H.active).toNat + 32 * i + 24) :
    t.getMem z = s.getMem z :=
  a.toInsertCtx.keepAt st.toInsertExit hn z lo nx out nt

theorem InsertCtx.searchMemory (c : InsertCtx l I H s)
    (st : InsertExit s t H.top.recs.length tw) : Traverse.SearchMemory s t := by
  intro z hz
  have ha := c.here.active.2
  have base := lists_low ha.le
  have ct := LowerFrames.count_le l
  have room := c.room
  have bank := Traverse.list_bank (l := l) (j := H.active + 1) ha
  rw [list_step ha] at bank
  refine c.keepAway st rfl z (by omega) (by rw [addr_lt ha]; omega) (by omega) ?_
  intro i e
  have := st.twinLt i e
  omega

theorem MatchAt.searchMemory (a : MatchAt l I H s li ri)
    (st : Stored s t v H.top.recs.length m tw) : Traverse.SearchMemory s t :=
  a.toInsertCtx.searchMemory st.toInsertExit

theorem InsertCtx.headFrame (c : InsertCtx l I H s)
    (st : InsertExit s t H.top.recs.length tw) : HeadFrame s t := by
  intro q lo hi _
  have ha := c.here.active.2
  have base := lists_low ha.le
  have := LowerFrames.count_le l
  exact c.keepAt st rfl q (by omega) (by rw [addr_lt ha]; omega)
    (.inl (by omega)) (fun i _ => by omega)

theorem MatchAt.headFrame (a : MatchAt l I H s li ri)
    (st : Stored s t v H.top.recs.length m tw) : HeadFrame s t :=
  a.toInsertCtx.headFrame st.toInsertExit

theorem InsertCtx.frame_keep (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) {off : Word} (ho : off.toNat < 64)
    (ne : j ≠ H.active ∨ off.toNat ≠ 0) :
    t.getMem (addr j + off) = s.getMem (addr j + off) := by
  have e := frame_off (l := l) hj ho
  have x := addr_lt (l := l) c.here.active.2
  have low := lists_ge_frames (l := l) (j := H.active) (by have := c.here.active.2; omega)
  have cl := LowerFrames.count_le l
  have ne' : j ≠ H.active ∨ off.toNat ≠ 0 := ne
  refine c.keepAt st hn _ (by omega) (by rw [e,x]; rcases ne' with h|h <;> omega)
    (.inl (by omega)) (fun i _ => by omega)

theorem MatchAt.frame_keep (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) {off : Word} (ho : off.toNat < 64)
    (ne : j ≠ H.active ∨ off.toNat ≠ 0) :
    t.getMem (addr j + off) = s.getMem (addr j + off) :=
  a.toInsertCtx.frame_keep st.toInsertExit hn hj ho ne

theorem frameDwords_spec {off : Word} (m : off ∈ frameDwords) : off.toNat < 64 ∧ off.toNat ≠ 0 := by
  simp only [frameDwords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem InsertCtx.first_word (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) :
    extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 := by
  by_cases e : j = H.active
  · subst e
    have := st.startEq
    rw [TopHash.start,TopHash.start,st.x4,c.here.frame] at this
    exact ze_inj this
  · have z : addr j + (0 : Word) = addr j := by simp
    have := c.frame_keep st hn hj (off := 0) (by decide) (.inl e)
    rw [z] at this
    rw [this]

theorem MatchAt.first_word (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) :
    extractWord32 (t.getMem (addr j)) 0 = extractWord32 (s.getMem (addr j)) 0 :=
  a.toInsertCtx.first_word st.toInsertExit hn hj

theorem InsertCtx.static (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (lo : 1 ≤ j) (hj : j < count l) : Static l j t :=
  (c.here.real.static j lo hj).transfer (addr_span hj).1
    (fun off m => c.frame_keep st hn hj (frameDwords_spec m).1 (.inr (frameDwords_spec m).2))
    (c.first_word st hn hj)

theorem MatchAt.static (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (lo : 1 ≤ j) (hj : j < count l) : Static l j t :=
  a.toInsertCtx.static st.toInsertExit hn lo hj

theorem InsertCtx.word24 (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (off : Word)
    (e : alignToDword off = 24) :
    t.getWord32 (addr j + off) = s.getWord32 (addr j + off) :=
  w32_keep (addr_span hj).1 off (by rw [e]; exact c.frame_keep st hn hj (by decide) (.inr (by decide)))

theorem MatchAt.word24 (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (off : Word)
    (e : alignToDword off = 24) :
    t.getWord32 (addr j + off) = s.getWord32 (addr j + off) :=
  a.toInsertCtx.word24 st.toInsertExit hn hj off e

theorem InsertCtx.finish_active (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) :
    t.getWord32 (addr H.active + 4) = (recAddr l H.active (n+1)).truncate 32 := by
  have hj := c.here.active.2
  have room := c.room
  have fit := lists_fit hj
  have e := st.endEq
  rw [c.slotN,TopHash.slot,st.x4,c.here.frame] at e
  rw [w32_hi (addr_span hj).1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at e
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,rec_toNat hj (by omega)]
  have := (extractWord32 (t.getMem (addr H.active)) 1).isLt
  omega

theorem MatchAt.finish_active (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) :
    t.getWord32 (addr H.active + 4) = (recAddr l H.active (n+1)).truncate 32 :=
  a.toInsertCtx.finish_active st.toInsertExit hn

theorem InsertCtx.finish_other (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (ne : j ≠ H.active) :
    t.getWord32 (addr j + 4) = s.getWord32 (addr j + 4) := by
  have z : addr j + (0 : Word) = addr j := by simp
  rw [w32_hi (addr_span hj).1,w32_hi (addr_span hj).1]
  have := c.frame_keep st hn hj (off := 0) (by decide) (.inl ne)
  rw [z] at this
  rw [this]

theorem MatchAt.finish_other (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j < count l) (ne : j ≠ H.active) :
    t.getWord32 (addr j + 4) = s.getWord32 (addr j + 4) :=
  a.toInsertCtx.finish_other st.toInsertExit hn hj ne

theorem InsertCtx.source_keep (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {f k : ℕ} (hf : f < leaves l)
    (hk : k < 9) : t.getMem (source f k) = s.getMem (source f k) := by
  have lt := source_lt hf hk
  have ge := source_ge hf hk
  have x := addr_lt (l := l) c.here.active.2
  have low := lists_ge_frames (l := l) (j := H.active) (by have := c.here.active.2; omega)
  refine c.keepAt st hn _ (by omega) (by rw [x]; omega) (.inl (by omega)) (fun i _ => by omega)

theorem MatchAt.source_keep (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {f k : ℕ} (hf : f < leaves l)
    (hk : k < 9) : t.getMem (source f k) = s.getMem (source f k) :=
  a.toInsertCtx.source_keep st.toInsertExit hn hf hk

theorem InsertCtx.regs (c : InsertCtx l I H s) (st : InsertExit s t n tw) (rec0 : Rec) :
    Regs (H.inserted tw rec0) t := by
  have r := c.here.real.regs
  have k (x : Reg) (h : x ∉ .x1 :: HT3.Matched.changed) : t.getReg x = s.getReg x := st.regs x h
  refine ⟨(k _ (by decide)).trans r.state,(k _ (by decide)).trans r.control,
    (k _ (by decide)).trans r.mode,(k _ (by decide)).trans r.root,
    (k _ (by decide)).trans r.batch,(k _ (by decide)).trans r.packet,
    (k _ (by decide)).trans r.size,(k _ (by decide)).trans r.output,?_,
    (k _ (by decide)).trans r.radix⟩
  rw [st.veto]
  cases tw <;> simp [Heap.inserted,r.veto]

theorem MatchAt.regs (a : MatchAt l I H s li ri) (st : Stored s t v n m tw) :
    Regs (H.matched l li ri v tw) t :=
  a.toInsertCtx.regs st.toInsertExit _

end Transfer

theorem lists_le {i k : ℕ} (le : i ≤ k) (hk : k ≤ count l) : (lists l i).toNat ≤ (lists l k).toNat := by
  rcases Nat.lt_or_eq_of_le le with h|h
  · have := lists_before (l := l) h hk; omega
  · rw [h]

/-- A record survives when its four dwords do. -/
theorem RecAt.transfer {p : Word} {x : Rec} (r : RecAt s p x) (al : p.toNat % 8 = 0)
    (k0 : t.getMem p = s.getMem p) (k8 : t.getMem (p+8) = s.getMem (p+8))
    (k16 : t.getMem (p+16) = s.getMem (p+16)) (k24 : t.getMem (p+24) = s.getMem (p+24)) :
    RecAt t p x :=
  ⟨k0.trans r.lo,k8.trans r.hi,
    (w32_keep al 16 (by rw [show alignToDword (16 : Word) = 16 by decide]; exact k16)).trans r.left,
    (w32_keep al 20 (by rw [show alignToDword (20 : Word) = 16 by decide]; exact k16)).trans r.right,
    (w32_keep al 24 (by rw [show alignToDword (24 : Word) = 24 by decide]; exact k24)).trans r.tag,
    (w32_keep al 28 (by rw [show alignToDword (28 : Word) = 24 by decide]; exact k24)).trans r.link⟩

theorem w32_at {p : Word} (al : p.toNat % 8 = 0) (s : MachineState) (off d : Word) (q : ℕ)
    (e : alignToDword off = d) (f : byteOffset off / 4 = q) :
    s.getWord32 (p + off) = extractWord32 (s.getMem (p + d)) q := by
  rw [w32 al s off,e,f]

/-- The twin keeps its fields and gets its flag. -/
theorem RecAt.flag {p : Word} {x : Rec} (r : RecAt s p x) (al : p.toNat % 8 = 0)
    (k0 : t.getMem p = s.getMem p) (k8 : t.getMem (p+8) = s.getMem (p+8))
    (k16 : t.getMem (p+16) = s.getMem (p+16))
    (k24 : t.getMem (p+24) = TopTwins.flag (s.getMem (p+24))) : RecAt t p x.flagged := by
  refine ⟨k0.trans r.lo,k8.trans r.hi,
    (w32_keep al 16 (by rw [show alignToDword (16 : Word) = 16 by decide]; exact k16)).trans r.left,
    (w32_keep al 20 (by rw [show alignToDword (20 : Word) = 16 by decide]; exact k16)).trans r.right,
    ?_,?_⟩
  · change t.getWord32 (p+24) = x.tag
    rw [← r.tag,w32_at al t 24 24 0 (by decide) (by decide),w32_at al s 24 24 0 (by decide) (by decide),
      k24]
    exact (TopTwins.flag_halves _).1
  · change t.getWord32 (p+28) = 1
    rw [w32_at al t 28 24 1 (by decide) (by decide),k24]
    exact (TopTwins.flag_halves _).2

theorem cap23 (l : Layer) {j : ℕ} (h : j = 2 ∨ j = 3) : 13 ≤ capacity l j := by
  rcases h with rfl|rfl <;> cases l <;> decide

theorem tagged_mem {F : Frame} {j b : ℕ} {p : Word} (m : p ∈ tagged l F j b) :
    ∃ k, k < F.recs.length ∧ p = recAddr l j k := by
  rw [tagged,List.mem_map] at m
  obtain ⟨k,hk,e⟩ := m
  rw [List.mem_filter,List.mem_range] at hk
  exact ⟨k,hk.1,e.symm⟩

section Transfer
variable {v : BitVec 256} {n m : ℕ} {tw : Option ℕ}

theorem InsertCtx.rec_keep (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) (off : Word) (ho : off.toNat < 32)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → (k ≠ i ∨ off.toNat ≠ 24))) :
    t.getMem (recAddr l j k + off) = s.getMem (recAddr l j k + off) := by
  have e := rec_off (l := l) hj hk ho
  have hA := c.here.active.2
  have x := addr_lt (l := l) hA
  have cl := LowerFrames.count_le l
  have room := c.room
  have lowj := lists_ge_frames (l := l) (j := j) (by omega)
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  have fitj := lists_fit hj
  have fitA := lists_fit hA
  have tl : ∀ i, tw = some i → i < n := fun i q => st.twin_lt q
  refine c.keepAt st hn _ (by omega) (by rw [e,x]; omega) ?_ ?_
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

theorem MatchAt.rec_keep (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) (off : Word) (ho : off.toNat < 32)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → (k ≠ i ∨ off.toNat ≠ 24))) :
    t.getMem (recAddr l j k + off) = s.getMem (recAddr l j k + off) :=
  a.toInsertCtx.rec_keep st.toInsertExit hn lo2 hj hk off ho ne

theorem InsertCtx.chains (ctx : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j = 2 ∨ j = 3) (ne : j ≠ H.active ∨ tw = none)
    {b : ℕ} (hb : b < 128) {d : Word}
    (c : LogHeads.Append.Chain s (cell l j b) (tagged l (H.frame j) j b) d) :
    LogHeads.Append.Chain t (cell l j b) (tagged l (H.frame j) j b) d := by
  have hA := ctx.here.active.2
  have cl := LowerFrames.count_le l
  have deep := ctx.two
  have c4 : 4 ≤ count l := count_ge l
  have hjc : j < count l := by omega
  have cap := cap23 l hj
  have room := ctx.here.real.room j (by omega) hjc
  have fitj := lists_fit hjc
  have step := list_step (l := l) (j := j) (by omega)
  have low2 := lists_ge_frames (l := l) (j := j) (by omega)
  have alj := lists_align (l := l) (j := j) (by omega)
  have x := addr_lt (l := l) hA
  have tl : ∀ i, tw = some i → i < n := fun i q => st.twin_lt q
  have arm := ctx.room
  have fitA := lists_fit hA
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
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
      refine ctx.keepAt st hn _ (by omega) nx ?_ (fun i e => by rw [tn] at e; cases e)
      rcases h with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases Nat.lt_or_gt_of_ne e with lt|gt
      · have := lists_before (l := l) lt (by omega)
        refine ctx.keepAt st hn _ (by omega) nx (.inl (by omega)) (fun i e => by have := tl i e; omega)
      · have := lists_before (l := l) gt (by omega)
        have stepA := list_step (l := l) (j := H.active) (by omega)
        refine ctx.keepAt st hn _ (by omega) nx (.inr (by omega)) (fun i e => by have := tl i e; omega)

/-- A bucket chain of a root child survives the match. At the active frame itself this needs
no twin, which holds at depth one. -/
theorem MatchAt.chains (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j : ℕ} (hj : j = 2 ∨ j = 3) (ne : j ≠ H.active ∨ tw = none)
    {b : ℕ} (hb : b < 128) {d : Word}
    (c : LogHeads.Append.Chain s (cell l j b) (tagged l (H.frame j) j b) d) :
    LogHeads.Append.Chain t (cell l j b) (tagged l (H.frame j) j b) d :=
  a.toInsertCtx.chains st.toInsertExit hn hj ne hb c

theorem InsertCtx.rec_keep0 (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i ∨ (0 : ℕ) ≠ 24)) :
    t.getMem (recAddr l j k) = s.getMem (recAddr l j k) := by
  have z : recAddr l j k + (0 : Word) = recAddr l j k := by simp
  have := c.rec_keep st hn lo2 hj hk 0 (by decide) ne
  rwa [z] at this

theorem MatchAt.rec_keep0 (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i ∨ (0 : ℕ) ≠ 24)) :
    t.getMem (recAddr l j k) = s.getMem (recAddr l j k) :=
  a.toInsertCtx.rec_keep0 st.toInsertExit hn lo2 hj hk ne

theorem InsertCtx.rec_plain (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) {x : Rec} (r : RecAt s (recAddr l j k) x)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i)) :
    RecAt t (recAddr l j k) x := by
  have ne' (off : ℕ) : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i ∨ off ≠ 24) := by
    rcases ne with h|⟨h1,h2,h3⟩
    · exact .inl h
    · exact .inr ⟨h1,h2,fun i e => .inl (h3 i e)⟩
  exact r.transfer (rec_span hj hk).1 (c.rec_keep0 st hn lo2 hj hk (ne' 0))
    (c.rec_keep st hn lo2 hj hk 8 (by decide) (ne' 8))
    (c.rec_keep st hn lo2 hj hk 16 (by decide) (ne' 16))
    (c.rec_keep st hn lo2 hj hk 24 (by decide) (ne' 24))

/-- An old record of any frame other than a twin of the active frame. -/
theorem MatchAt.rec_plain (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {j k : ℕ} (lo2 : 2 ≤ j) (hj : j < count l)
    (hk : k < capacity l j) {x : Rec} (r : RecAt s (recAddr l j k) x)
    (ne : j ≠ H.active ∨ (j = H.active ∧ k < n ∧ ∀ i, tw = some i → k ≠ i)) :
    RecAt t (recAddr l j k) x :=
  a.toInsertCtx.rec_plain st.toInsertExit hn lo2 hj hk r ne

theorem InsertCtx.rec_twin (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) {i : ℕ} (e : tw = some i) {x : Rec}
    (r : RecAt s (recAddr l H.active i) x) : RecAt t (recAddr l H.active i) x.flagged := by
  have hA := c.here.active.2
  have il := st.twin_lt e
  have room := c.room
  have hk : i < capacity l H.active := by omega
  have ne' (off : ℕ) (h : off ≠ 24) :
      H.active ≠ H.active ∨ (H.active = H.active ∧ i < n ∧ ∀ i', tw = some i' → i ≠ i' ∨ off ≠ 24) :=
    .inr ⟨rfl,il,fun _ _ => .inr h⟩
  have tw24 := st.twin i e
  rw [c.old] at tw24
  exact r.flag (rec_span hA hk).1 (c.rec_keep0 st hn c.two hA hk (ne' 0 (by decide)))
    (c.rec_keep st hn c.two hA hk 8 (by decide) (ne' 8 (by decide)))
    (c.rec_keep st hn c.two hA hk 16 (by decide) (ne' 16 (by decide))) tw24

theorem MatchAt.rec_twin (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) {i : ℕ} (e : tw = some i) {x : Rec}
    (r : RecAt s (recAddr l H.active i) x) : RecAt t (recAddr l H.active i) x.flagged :=
  a.toInsertCtx.rec_twin st.toInsertExit hn e r

/-- The new record. -/
theorem MatchAt.new_rec (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) (hm : m = LogHeap.modulus l (H.active / 2)) :
    RecAt t (recAddr l H.active n) (pairRec l H li ri v m (if tw.isSome then 1 else 0)) := by
  have hA := a.here.active.2
  have room := a.room
  have S : TopHash.slot s = recAddr l H.active n := by rw [a.here.slot a.two,hn]
  have al : (recAddr l H.active n).toNat % 8 = 0 := (rec_span hA (by omega)).1
  have rc := st.record
  have rlo := rc.lo
  have rhi := rc.hi
  have rl := rc.left
  have rr := rc.right
  have rt := rc.label
  rw [S] at rlo rhi rl rr rt
  have fit := fits_of_pos a.pmod
  refine ⟨rlo,rhi,?_,?_,?_,?_⟩
  · rw [w32_at al t 16 16 0 (by decide) (by decide),rl,a.left]; rfl
  · rw [w32_at al t 20 16 1 (by decide) (by decide),rr,a.right]; rfl
  · rw [w32_at al t 24 24 0 (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [rt]
    change _ = (v.toNat % 2^120 % m) % 2^32
    have : 0 < m := by rw [hm]; exact fit.1
    have : m ≤ 2^19 := by rw [hm]; exact fit.2.1
    have : v.toNat % 2^120 % m < m := Nat.mod_lt _ (by omega)
    omega
  · rw [w32_at al t 28 24 1 (by decide) (by decide)]
    have nf := st.newFlag
    rw [S] at nf
    exact nf

theorem insertFrame_length (H : Heap) (tw : Option ℕ) (r : Rec) :
    (insertFrame H tw r).recs.length = H.top.recs.length + 1 := by
  cases tw <;> simp [insertFrame]

theorem matchedFrame_length (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) (tw : Option ℕ) :
    (matchedFrame l H li ri v tw).recs.length = H.top.recs.length + 1 :=
  insertFrame_length H tw _

theorem InsertCtx.transfer (c : InsertCtx l I H s) (st : InsertExit s t n tw)
    (hn : n = H.top.recs.length) (d4 : 4 ≤ H.active) {rec0 : Rec}
    (nr : RecAt t (recAddr l H.active H.top.recs.length) rec0) :
    Realizes l I (H.inserted tw rec0) t := by
  have room := c.room
  have upd (j : ℕ) : (H.inserted tw rec0).frame j =
      if j = H.active then insertFrame H tw rec0 else H.frame j := by
    simp only [Heap.inserted,Function.update_apply]
  refine ⟨fun j lo hj => c.static st hn lo hj,?_,?_,?_,?_,?_,?_,?_,?_,?_,c.regs st rec0⟩
  · intro j lo hj
    rw [upd]
    split_ifs with e
    · subst e
      rw [insertFrame_length,← hn]
      exact c.finish_active st hn
    · exact (c.finish_other st hn hj e).trans (c.here.real.finish j lo hj)
  · intro j lo hj
    rw [upd,c.word24 st hn hj 24 (by decide),c.here.real.step j lo hj]
    split_ifs with e <;> rfl
  · intro j lo hj
    rw [upd,c.word24 st hn hj 28 (by decide),c.here.real.cur j lo hj]
    split_ifs with e <;> rfl
  · intro j lo hj
    rw [upd]
    split_ifs with e
    · subst e; rw [insertFrame_length]; omega
    · exact c.here.real.room j lo hj
  · rw [upd,if_neg (by omega)]; exact c.here.real.root
  · intro j lo hj k hk
    rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk]
    rw [upd] at hk ⊢
    by_cases e : j = H.active
    · subst e
      rw [if_pos rfl] at hk ⊢
      rw [insertFrame_length] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt|eq
      · have r := c.here.real.recs H.active lo hj k lt
        have cap : k < capacity l H.active := by omega
        have g : (H.frame H.active).recs.get ⟨k,lt⟩ = H.top.recs[k] := rfl
        rw [g] at r
        cases tw with
        | none =>
          have : (insertFrame H none rec0).recs.getD k ⟨0,0,0,0,0,0⟩ = H.top.recs[k] := by
            simp only [insertFrame]
            rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left lt]
          rw [this]
          exact c.rec_plain st hn lo hj cap r (.inr ⟨rfl,by omega,fun _ e => by cases e⟩)
        | some i =>
          have len : (H.top.recs.set i (H.top.recs.getD i ⟨0,0,0,0,0,0⟩).flagged).length =
              H.top.recs.length := List.length_set ..
          have : (insertFrame H (some i) rec0).recs.getD k ⟨0,0,0,0,0,0⟩ =
              if i = k then (H.top.recs.getD i ⟨0,0,0,0,0,0⟩).flagged else H.top.recs[k] := by
            simp only [insertFrame]
            rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left (by rw [len]; exact lt),
              List.getElem_set]
          rw [this]
          split_ifs with ki
          · subst ki
            rw [List.getD_eq_getElem _ _ lt]
            exact c.rec_twin st hn rfl r
          · exact c.rec_plain st hn lo hj cap r
              (.inr ⟨rfl,by omega,fun i' e => by cases e; exact fun h => ki h.symm⟩)
      · have : (insertFrame H tw rec0).recs.getD k ⟨0,0,0,0,0,0⟩ = rec0 := by
          subst eq
          cases tw <;> simp [insertFrame]
        rw [this,eq]
        exact nr
    · rw [if_neg e] at hk ⊢
      have room' := c.here.real.room j lo hj
      have r := c.here.real.recs j lo hj k hk
      rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk] at r
      exact c.rec_plain st hn lo hj (by omega) r (.inl e)
  · intro j hj b hb
    have ne : j ≠ H.active := by omega
    rw [upd,if_neg ne]
    obtain ⟨d,ch⟩ := c.here.real.chains j hj b hb
    exact ⟨d,c.chains st hn hj (.inl ne) hb ch⟩
  · intro f hf k hk
    exact (c.source_keep st hn hf hk).trans (c.here.real.triples f hf k hk)
  · exact st.tree.trans c.here.real.tree

/-- The new heap is realized after the match. -/
theorem MatchAt.transfer (a : MatchAt l I H s li ri) (st : Stored s t v n m tw)
    (hn : n = H.top.recs.length) (hm : m = LogHeap.modulus l (H.active / 2)) (d4 : 4 ≤ H.active) :
    Realizes l I (H.matched l li ri v tw) t :=
  a.toInsertCtx.transfer st.toInsertExit hn d4
    (by have h := a.new_rec st hn hm; rw [hn,hm] at h; exact h)

/-- The state at the resume word 18 after a nonroot insertion at slot `n` of the active frame. -/
structure AtResume (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) (n : ℕ) : Prop where
  real : Realizes l I H t
  pc : t.pc = loc (seekPC l) 18
  active : 2 ≤ H.active ∧ H.active < count l
  frame : t.getReg .x4 = addr H.active
  record : t.getReg .x8 = recAddr l H.active n
  cursor : t.getReg .x16 = recAddr l H.active n + 32

/-- Phase rule 5 (nonroot), logical side: the machine exit `Stored` of a match realizes
`H.matched` with the twin found by `firstTwin`, at the resume word. -/
theorem MatchAt.resume (a : MatchAt l I H s li ri) (d4 : 4 ≤ H.active)
    (st : Stored s t v H.top.recs.length (LogHeap.modulus l (H.active / 2)) tw)
    (first : TwinSpec s v H.top.recs.length tw)
    (pc : t.pc = loc (seekPC l) 18) (x8 : t.getReg .x8 = TopHash.slot s)
    (x16 : t.getReg .x16 = TopHash.slot s + 32) :
    tw = firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v) ∧
      AtResume l I (H.matched l li ri v tw) t H.top.recs.length := by
  refine ⟨a.twin_eq first,a.transfer st rfl rfl d4,pc,⟨a.two,a.here.active.2⟩,
    st.x4.trans a.here.frame,?_,?_⟩
  · rw [x8,a.here.slot a.two]; rfl
  · rw [x16,a.here.slot a.two]; rfl
end Transfer

end Alias29.U2752.LogHeap.Logical
