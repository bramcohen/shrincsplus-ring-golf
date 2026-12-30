import SignLogHeapRuleMatch2752
import SignLogHeadExtend2752

/-!
Phase rule 6 of the paid traversal at the root children, logical side: the indexed append
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Transition proof and termination", item 6;
cost plan H7).

At a join whose parent is the root (`a = 2, 3`) the new record of the match is not compared with
older slots. It is appended to the bucket chain of its label at the root child instead.

* `Heap.label l H v` is the bucket, `v mod 2^120 mod m` with `m` the root modulus (at most 128,
  `modulus_root`).
* `appendedFrame`, `Heap.appended`: the last record of that bucket, if any, gets the new slot as
  its link (`Rec.linked`), and the new record (link 0) is appended. The veto is unchanged.
* `tagIdx_appended`: every other bucket keeps its slots, and this bucket gains exactly the new slot.
* `Appended l I H s u t li ri v d` bundles the hypotheses: `MatchAt` at a root child, the store
  exit `Stored s u v n m none`, the append helper's register frame (`RegsPreserved clobber u t`)
  and its one write of the new slot into the terminal cell `d` of the bucket chain read in `s`
  (`Outcome.saved` of `SignLogHeadAppend2752`). The END increment and the cell write touch
  different words, so a run that increments END after the append meets the hypothesis with `u`
  the state with both the record store and END applied.
* `Appended.realizes`: `t` realizes `H.appended l li ri v`.

The hypotheses are jointly satisfiable: they describe one run of the match at a root child whose
label bucket has fewer than 256 records with limbs different from the reply, as
`LogHeads.Append.walk` produces it. The successful step count is `walk_exact` /
`indexed_exact` in `SignLogHeadAppendExact2752`. No other assumptions.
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

variable {l : Layer} {I : Inputs} {H : Heap} {s u t : MachineState} {j k li ri : ℕ}
  {v : BitVec 256} {n m : ℕ}

/-- The bucket of the new record: its label. -/
def Heap.label (l : Layer) (H : Heap) (v : BitVec 256) : ℕ :=
  v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)

/-- The slots of a frame with tag `b`, in increasing order. -/
def tagIdx (F : Frame) (b : ℕ) : List ℕ :=
  (List.range F.recs.length).filter fun k => (F.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 b

theorem tagged_eq (F : Frame) (j b : ℕ) : tagged l F j b = (tagIdx F b).map (recAddr l j) := rfl

/-- A record with its link set to `p`. -/
def Rec.linked (r : Rec) (p : Word) : Rec := { r with link := p.truncate 32 }

/-- The root child after the append: the last record of the bucket, if any, links to the new
slot, and the new record (link zero) is appended. -/
def appendedFrame (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) : Frame :=
  let rs := H.top.recs
  let rs' := match (tagIdx H.top (H.label l v)).getLast? with
    | none => rs
    | some i => rs.set i ((rs.getD i ⟨0,0,0,0,0,0⟩).linked (recAddr l H.active rs.length))
  ⟨rs' ++ [pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) 0],H.top.step,H.top.cur⟩

/-- The heap after a match and append at a root child. -/
def Heap.appended (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) : Heap :=
  { frame := Function.update H.frame H.active (appendedFrame l H li ri v)
    active := H.active
    veto := H.veto }

theorem Chain.last_eq {a d : Word} {xs : List Word} (c : LogHeads.Append.Chain s a xs d) :
    (xs = [] ∧ d = a) ∨ ∃ p, xs.getLast? = some p ∧ d = p + 28 := by
  induction c with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons a p d xs _ _ _ tail ih =>
    right
    rcases ih with ⟨e,h⟩|⟨q,e,h⟩
    · subst e; exact ⟨p,rfl,h⟩
    · cases xs with
      | nil => cases e
      | cons x ys => exact ⟨q,by rw [List.getLast?_cons_cons]; exact e,h⟩

theorem kd {d : Word} {x : BitVec 32} (out : t.mem = (u.setWord32 d x).mem) {z : Word}
    (ne : z ≠ alignToDword d) : t.getMem z = u.getMem z := by
  have : t.getMem z = (u.setWord32 d x).getMem z := by
    unfold MachineState.getMem; rw [out]
  rw [this,WordMem.setWord32_eq]
  exact MachineState.getMem_setMem_ne ne

theorem kw {d : Word} {x : BitVec 32} (out : t.mem = (u.setWord32 d x).mem) {q : Word}
    (hd : d.toNat % 4 = 0) (hq : q.toNat % 4 = 0) (ne : d ≠ q) : t.getWord32 q = u.getWord32 q := by
  have : t.getWord32 q = (u.setWord32 d x).getWord32 q := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq]
    unfold MachineState.getMem; rw [out]
  rw [this,WordMem.getWord32_setWord32_ne u d q x hd hq ne]

theorem kw_same {d : Word} {x : BitVec 32} (out : t.mem = (u.setWord32 d x).mem) :
    t.getWord32 d = x := by
  have : t.getWord32 d = (u.setWord32 d x).getWord32 d := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq]
    unfold MachineState.getMem; rw [out]
  rw [this,WordMem.getWord32_setWord32_same]

theorem linked_tag (rs : List Rec) (i : ℕ) (p : Word) (k : ℕ) :
    ((rs.set i ((rs.getD i ⟨0,0,0,0,0,0⟩).linked p)).getD k ⟨0,0,0,0,0,0⟩).tag =
      (rs.getD k ⟨0,0,0,0,0,0⟩).tag := by
  by_cases e : i = k
  · subst e
    by_cases h : i < rs.length
    · rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_set_self]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_set_ne e]

theorem modulus_root (l : Layer) : 0 < LogHeap.modulus l 1 ∧ LogHeap.modulus l 1 ≤ 128 := by
  cases l <;> decide

/-- The records of the active frame before the new one. -/
def oldRecs (l : Layer) (H : Heap) (v : BitVec 256) : List Rec :=
  match (tagIdx H.top (H.label l v)).getLast? with
  | none => H.top.recs
  | some i => H.top.recs.set i ((H.top.recs.getD i ⟨0,0,0,0,0,0⟩).linked (recAddr l H.active H.top.recs.length))

theorem appended_recs (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) :
    (appendedFrame l H li ri v).recs =
      oldRecs l H v ++ [pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) 0] := by
  unfold appendedFrame oldRecs; split <;> rfl

theorem oldRecs_len (l : Layer) (H : Heap) (v : BitVec 256) :
    (oldRecs l H v).length = H.top.recs.length := by
  unfold oldRecs; split <;> simp

theorem appended_len (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) :
    (appendedFrame l H li ri v).recs.length = H.top.recs.length + 1 := by
  rw [appended_recs,List.length_append,oldRecs_len]; rfl

theorem oldRecs_tag (l : Layer) (H : Heap) (v : BitVec 256) (k : ℕ) :
    ((oldRecs l H v).getD k ⟨0,0,0,0,0,0⟩).tag = (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag := by
  unfold oldRecs; split
  · rfl
  · exact linked_tag _ _ _ _

theorem tagIdx_appended (l : Layer) (H : Heap) (li ri : ℕ) (v : BitVec 256) (b : ℕ) :
    tagIdx (appendedFrame l H li ri v) b = tagIdx H.top b ++
      (if BitVec.ofNat 32 (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)) = BitVec.ofNat 32 b
        then [H.top.recs.length] else []) := by
  unfold tagIdx
  rw [appended_len,List.range_succ,List.filter_append]
  congr 1
  · apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [appended_recs,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [oldRecs_len]; exact hk),
      ← List.getD_eq_getElem?_getD,oldRecs_tag]
  · rw [appended_recs,List.filter_cons,List.filter_nil,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [oldRecs_len]),oldRecs_len,Nat.sub_self]
    simp only [List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
    split_ifs with h1 h2 h2 <;> first | rfl | simp_all [pairRec]

/-- Bucket chains read 32-bit cells only. -/
theorem Chain.keep_word {a d : Word} {xs : List Word} (c : LogHeads.Append.Chain u a xs d)
    (G : Word → Prop) (ga : G a) (gx : ∀ p ∈ xs, G (p + 28))
    (keep : ∀ q, G q → t.getWord32 q = u.getWord32 q) :
    LogHeads.Append.Chain t a xs d := by
  induction c with
  | nil valid zero =>
    refine .nil valid ?_
    rw [LogHeads.Append.pointer,keep _ ga]; exact zero
  | cons valid read node _ ih =>
    refine .cons valid ?_ node (ih (gx _ (List.mem_cons_self ..)) (fun q m => gx q (List.mem_cons_of_mem _ m)))
    rw [← read,LogHeads.Append.pointer,LogHeads.Append.pointer,keep _ ga]

/-- The match at a root child followed by a successful indexed append. `u` is the state after the
store of the new record (the exit `Stored` with no twin), `t` the state after the append helper,
which writes the new slot into the terminal cell `d` of the bucket chain. -/
structure Appended (l : Layer) (I : Inputs) (H : Heap) (s u t : MachineState) (li ri : ℕ)
    (v : BitVec 256) (d : Word) : Prop where
  mat : MatchAt l I H s li ri
  one : H.active = 2 ∨ H.active = 3
  st : Stored s u v H.top.recs.length (LogHeap.modulus l (H.active / 2)) none
  regs : RegsPreserved LogHeads.Append.clobber u t
  out : t.mem = (u.setWord32 d ((recAddr l H.active H.top.recs.length).truncate 32)).mem
  chain : LogHeads.Append.Chain s (cell l H.active (H.label l v))
    (tagged l H.top H.active (H.label l v)) d

section Append
variable {d : Word}

theorem Appended.half (e : Appended l I H s u t li ri v d) : H.active / 2 = 1 := by
  rcases e.one with h|h <;> rw [h]

theorem Appended.label_lt (e : Appended l I H s u t li ri v d) : H.label l v < 128 := by
  have := modulus_root l
  unfold Heap.label
  rw [e.half]
  have := Nat.mod_lt (v.toNat % 2^120) this.1
  omega

theorem cell_nat' {j b : ℕ} (hj : j < count l) (hb : b < 128) :
    (cell l j b).toNat = (lists l j).toNat + 32 * capacity l j + 4 * b := by
  have hl := limit_nat (l := l) hj
  have fit := lists_fit hj
  rw [cell,heads,BitVec.toNat_add,hl,w,BitVec.toNat_ofNat]
  omega

/-- Where the terminal cell is: the head cell of an empty bucket, or the link of its last record. -/
theorem Appended.dcase (e : Appended l I H s u t li ri v d) :
    ((tagIdx H.top (H.label l v)).getLast? = none ∧ d = cell l H.active (H.label l v)) ∨
    ∃ i, (tagIdx H.top (H.label l v)).getLast? = some i ∧ i < H.top.recs.length ∧
      d = recAddr l H.active i + 28 := by
  rcases Chain.last_eq e.chain with ⟨h,q⟩|⟨p,h,q⟩
  · rw [tagged_eq,List.map_eq_nil_iff] at h
    exact .inl ⟨by rw [h]; rfl,q⟩
  · rw [tagged_eq,List.getLast?_map] at h
    rcases g : (tagIdx H.top (H.label l v)).getLast? with _|i
    · rw [g] at h; cases h
    · rw [g] at h
      cases h
      have mem := List.mem_of_getLast? g
      rw [tagIdx,List.mem_filter,List.mem_range] at mem
      exact .inr ⟨i,rfl,mem.1,q⟩

/-- The layout facts every keep below uses. -/
structure Lay (l : Layer) (H : Heap) (v : BitVec 256) (d : Word) : Prop where
  hA : H.active < count l
  two : 2 ≤ H.active
  cap : 13 ≤ capacity l H.active
  room : H.top.recs.length < capacity l H.active
  step : (lists l (H.active+1)).toNat = (lists l H.active).toNat + 72 * capacity l H.active
  low : 0xb1000 ≤ (lists l H.active).toNat
  al : (lists l H.active).toNat % 8 = 0
  fit : (lists l H.active).toNat + 72 * capacity l H.active ≤ 0xfcf000
  d4 : d.toNat % 4 = 0
  dlo : (lists l H.active).toNat + 28 ≤ d.toNat
  dhi : d.toNat < (lists l H.active).toNat + 32 * capacity l H.active + 512
  dout : d.toNat + 4 ≤ (lists l H.active).toNat + 32 * H.top.recs.length ∨
    (lists l H.active).toNat + 32 * capacity l H.active ≤ d.toNat
  drec : d.toNat < (lists l H.active).toNat + 32 * capacity l H.active →
    d.toNat % 32 = ((lists l H.active).toNat + 28) % 32

theorem Appended.lay (e : Appended l I H s u t li ri v d) : Lay l H v d := by
  have hA := e.mat.here.active.2
  have cl := LowerFrames.count_le l
  have cap := cap23 l e.one
  have room := e.mat.room
  have fit := lists_fit hA
  have al := lists_align (l := l) (j := H.active) (by omega)
  have bl := e.label_lt
  refine ⟨hA,e.mat.two,cap,room,list_step hA,lists_ge_frames (by omega),al,fit,?_,?_,?_,?_,?_⟩ <;>
  rcases e.dcase with ⟨_,q⟩|⟨i,_,il,q⟩ <;> subst q <;>
  first
  | (rw [cell_nat' hA bl]; omega)
  | (rw [rec_off hA (by omega) (by decide)]; simp only [show (28 : Word).toNat = 28 from rfl]; omega)
  | (intro h; rw [cell_nat' hA bl] at h; omega)
  | (intro _; rw [rec_off hA (by omega) (by decide)]; simp only [show (28 : Word).toNat = 28 from rfl]; omega)
  | (rw [cell_nat' hA bl]; exact .inr (by omega))
  | (rw [rec_off hA (by omega) (by decide)]; simp only [show (28 : Word).toNat = 28 from rfl]; exact .inl (by omega))

/-- Dwords other than the terminal cell's are kept by the append. -/
theorem Appended.kd' (e : Appended l I H s u t li ri v d) {z : Word} (al : z.toNat % 8 = 0)
    (ne : z.toNat + 8 ≤ d.toNat ∨ d.toNat + 4 ≤ z.toNat) : t.getMem z = u.getMem z := by
  refine kd e.out (fun q => ?_)
  have := congrArg BitVec.toNat q
  rw [alignToDword_toNat] at this
  have := e.lay.d4
  omega

/-- Words other than the terminal cell are kept by the append. -/
theorem Appended.kw' (e : Appended l I H s u t li ri v d) {q : Word} (al : q.toNat % 4 = 0)
    (ne : q.toNat ≠ d.toNat) : t.getWord32 q = u.getWord32 q :=
  kw e.out e.lay.d4 al (fun h => ne (by rw [h]))

theorem frameDwords_al {off : Word} (m : off ∈ frameDwords) : off.toNat % 8 = 0 ∧ off.toNat < 64 := by
  simp only [frameDwords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Appended.frame_far (e : Appended l I H s u t li ri v d) {j : ℕ} (hj : j < count l)
    {off : Word} (ho : off.toNat < 64) : (addr j + off).toNat + 8 ≤ d.toNat := by
  have L := e.lay
  have cl := LowerFrames.count_le l
  rw [frame_off hj ho]
  have := L.low; have := L.dlo
  omega

theorem Appended.static (e : Appended l I H s u t li ri v d) {j : ℕ} (lo : 1 ≤ j) (hj : j < count l) :
    Static l j t := by
  have z : addr j + (0 : Word) = addr j := by simp
  have al := (addr_span hj).1
  refine (e.mat.static e.st rfl lo hj).transfer al (fun off m => ?_) ?_
  · have f := frameDwords_al m
    refine e.kd' (by rw [frame_off hj f.2]; omega) (.inl (e.frame_far hj f.2))
  · have := e.kd' (z := addr j) al (.inl (by have := e.frame_far hj (off := 0) (by decide); rwa [z] at this))
    rw [this]

theorem Appended.word (e : Appended l I H s u t li ri v d) {j : ℕ} (hj : j < count l)
    {off : Word} (ho : off.toNat < 64) (a4 : off.toNat % 4 = 0) :
    t.getWord32 (addr j + off) = u.getWord32 (addr j + off) := by
  have := e.frame_far hj ho
  refine e.kw' (by rw [frame_off hj ho]; omega) (by omega)

/-- A record whose 32 bytes miss the terminal cell is kept by the append. -/
theorem Appended.rec_t (e : Appended l I H s u t li ri v d) {p : Word} {x : Rec} (r : RecAt u p x)
    (al : p.toNat % 8 = 0) (fp : p.toNat + 32 ≤ 2^24)
    (ne : p.toNat + 32 ≤ d.toNat ∨ d.toNat + 4 ≤ p.toNat) : RecAt t p x := by
  have o (c : Word) (hc : c.toNat < 32) : (p + c).toNat = p.toNat + c.toNat := by
    rw [BitVec.toNat_add]; omega
  have h8 : (8 : Word).toNat = 8 := rfl
  have h16 : (16 : Word).toNat = 16 := rfl
  have h20 : (20 : Word).toNat = 20 := rfl
  have h24 : (24 : Word).toNat = 24 := rfl
  have h28 : (28 : Word).toNat = 28 := rfl
  refine r.transfer al (e.kd' al (by omega)) ?_ ?_ ?_
  · exact e.kd' (by rw [o 8 (by decide)]; omega) (by rw [o 8 (by decide)]; omega)
  · exact e.kd' (by rw [o 16 (by decide)]; omega) (by rw [o 16 (by decide)]; omega)
  · exact e.kd' (by rw [o 24 (by decide)]; omega) (by rw [o 24 (by decide)]; omega)

/-- The last record of the bucket gets the new slot as its link. -/
theorem Appended.rec_link (e : Appended l I H s u t li ri v d) {p : Word} {x : Rec}
    (r : RecAt u p x) (al : p.toNat % 8 = 0) (fp : p.toNat + 32 ≤ 2^24) (hd : d = p + 28) :
    RecAt t p (x.linked (recAddr l H.active H.top.recs.length)) := by
  have o (c : Word) (hc : c.toNat < 32) : (p + c).toNat = p.toNat + c.toNat := by
    rw [BitVec.toNat_add]; omega
  have h8 : (8 : Word).toNat = 8 := rfl
  have h16 : (16 : Word).toNat = 16 := rfl
  have h20 : (20 : Word).toNat = 20 := rfl
  have h24 : (24 : Word).toNat = 24 := rfl
  have h28 : (28 : Word).toNat = 28 := rfl
  have dn : d.toNat = p.toNat + 28 := by rw [hd,o 28 (by decide),h28]
  refine ⟨(e.kd' al (by omega)).trans r.lo,?_,?_,?_,?_,?_⟩
  · exact (e.kd' (by rw [o 8 (by decide)]; omega) (by rw [o 8 (by decide)]; omega)).trans r.hi
  · exact (e.kw' (by rw [o 16 (by decide)]; omega) (by rw [o 16 (by decide)]; omega)).trans r.left
  · exact (e.kw' (by rw [o 20 (by decide)]; omega) (by rw [o 20 (by decide)]; omega)).trans r.right
  · exact (e.kw' (by rw [o 24 (by decide)]; omega) (by rw [o 24 (by decide)]; omega)).trans r.tag
  · rw [← hd]; exact kw_same e.out

theorem Appended.triple_keep (e : Appended l I H s u t li ri v d) {f k : ℕ}
    (hf : f < Alias29.U2752.LogHeap.Logical.leaves l) (hk : k < 9) :
    t.getMem (Logical.source f k) = u.getMem (Logical.source f k) := by
  have lt := source_lt hf hk
  have L := e.lay
  have := L.low; have := L.dlo
  have sn : (Logical.source f k).toNat = 0x80000 + 72 * f + 8 * k := by
    have := source_lt hf hk
    rw [Logical.source,w,BitVec.toNat_ofNat] at this ⊢
    have lv : Alias29.U2752.LogHeap.Logical.leaves l ≤ 992 := by
      cases l <;> decide
    exact Nat.mod_eq_of_lt (by omega)
  exact e.kd' (by omega) (.inl (by omega))

theorem Appended.tree (e : Appended l I H s u t li ri v d) : t.getMem 0x2008 = u.getMem 0x2008 := by
  have L := e.lay
  have := L.low; have := L.dlo
  exact e.kd' (by decide) (.inl (by rw [show (0x2008 : Word).toNat = 0x2008 from rfl]; omega))

theorem Appended.regs' (e : Appended l I H s u t li ri v d) : Regs (H.appended l li ri v) t := by
  have r := e.mat.regs e.st
  have k (x : Reg) (h : x ∉ LogHeads.Append.clobber) : t.getReg x = u.getReg x := e.regs x h
  refine ⟨(k _ (by decide)).trans r.state,(k _ (by decide)).trans r.control,
    (k _ (by decide)).trans r.mode,(k _ (by decide)).trans r.root,(k _ (by decide)).trans r.batch,
    (k _ (by decide)).trans r.packet,(k _ (by decide)).trans r.size,(k _ (by decide)).trans r.output,
    ?_,(k _ (by decide)).trans r.radix⟩
  rw [k _ (by decide),r.veto]
  cases h : H.veto <;> simp [Heap.matched,Heap.appended,h]

theorem Appended.upd (e : Appended l I H s u t li ri v d) (j : ℕ) :
    (H.appended l li ri v).frame j = if j = H.active then appendedFrame l H li ri v else H.frame j := by
  simp only [Heap.appended,Function.update_apply]

theorem Appended.slot_nat (e : Appended l I H s u t li ri v d) :
    (recAddr l H.active H.top.recs.length).toNat = (lists l H.active).toNat + 32 * H.top.recs.length :=
  rec_toNat e.lay.hA (Nat.le_of_lt e.lay.room)

/-- The pending new slot: a node with a zero link, apart from the terminal cell. -/
theorem Appended.pending (e : Appended l I H s u t li ri v d) :
    LogHeads.Append.Pending u d (recAddr l H.active H.top.recs.length) := by
  have L := e.lay
  have sn := e.slot_nat
  have nr := e.mat.new_rec e.st rfl rfl
  have o (c : Word) (hc : c.toNat < 32) :
      (recAddr l H.active H.top.recs.length + c).toNat = (lists l H.active).toNat + 32 * H.top.recs.length + c.toNat :=
    rec_off L.hA L.room hc
  have h8 : (8 : Word).toNat = 8 := rfl
  have h28 : (28 : Word).toNat = 28 := rfl
  have hlow := L.low; have hfit := L.fit; have hal := L.al; have hroom := L.room
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro z
    have z' := congrArg BitVec.toNat z
    rw [sn,show (0 : Word).toNat = 0 from rfl] at z'
    omega
  · exact accessValid_of_nat _ _ (by rw [sn]; unfold MEMORY_BYTES; omega) (by rw [sn]; omega)
  · exact accessValid_of_nat _ _ (by rw [o 8 (by decide)]; unfold MEMORY_BYTES; omega)
      (by rw [o 8 (by decide)]; omega)
  · exact accessValid_of_nat _ _ (by rw [o 28 (by decide)]; unfold MEMORY_BYTES; omega)
      (by rw [o 28 (by decide)]; omega)
  · exact ze_trunc _ (by rw [sn]; omega)
  · intro q
    have := congrArg BitVec.toNat q
    rw [o 28 (by decide)] at this
    rcases L.dout with h|h <;> omega
  · rw [LogHeads.Append.pointer,nr.link]; rfl

theorem Appended.recs' (e : Appended l I H s u t li ri v d) {j : ℕ} (lo : 2 ≤ j) (hj : j < count l)
    {k : ℕ} (hk : k < ((H.appended l li ri v).frame j).recs.length) :
    RecAt t (recAddr l j k) (((H.appended l li ri v).frame j).recs.get ⟨k,hk⟩) := by
  have L := e.lay
  have a := e.mat
  have cl := LowerFrames.count_le l
  have room := L.room
  have fit := L.fit
  have hA := L.hA
  rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk]
  rw [e.upd] at hk ⊢
  by_cases ja : j = H.active
  · subst ja
    rw [if_pos rfl] at hk ⊢
    rw [appended_len] at hk
    have sn := e.slot_nat
    have alA := L.al
    rw [appended_recs,List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt|eq
    · rw [List.getElem?_append_left (by rw [oldRecs_len]; exact lt),← List.getD_eq_getElem?_getD]
      have kn := rec_toNat (l := l) L.hA (Nat.le_of_lt (Nat.lt_trans lt L.room))
      have kal : (recAddr l H.active k).toNat % 8 = 0 := by rw [kn]; omega
      have kfit : (recAddr l H.active k).toNat + 32 ≤ 2^24 := by rw [kn]; have := L.fit; omega
      have r0 := a.here.real.recs H.active lo hj k lt
      have g : (H.frame H.active).recs.get ⟨k,lt⟩ = H.top.recs.getD k ⟨0,0,0,0,0,0⟩ := by
        rw [List.get_eq_getElem,List.getD_eq_getElem _ _ lt]; rfl
      rw [g] at r0
      have ru := a.rec_plain e.st rfl lo hj (Nat.lt_trans lt L.room) r0
        (.inr ⟨rfl,lt,fun _ h => by cases h⟩)
      rcases e.dcase with ⟨gl,q⟩|⟨i,gl,il,q⟩
      · unfold oldRecs; rw [gl]
        have dn : d.toNat = (lists l H.active).toNat + 32 * capacity l H.active + 4 * H.label l v := by
          rw [q]; exact cell_nat' L.hA e.label_lt
        exact e.rec_t ru kal kfit (.inl (by have := L.room; omega))
      · unfold oldRecs; rw [gl]
        have dn : d.toNat = (lists l H.active).toNat + 32 * i + 28 := by
          rw [q,rec_off L.hA (by omega) (by decide)]; rfl
        rw [List.getD_eq_getElem?_getD,List.getElem?_set]
        by_cases ik : i = k
        · subst ik
          rw [if_pos rfl,if_pos (by exact lt),Option.getD_some]
          exact e.rec_link ru kal kfit (by
            apply BitVec.eq_of_toNat_eq
            rw [rec_off L.hA (by omega) (by decide),dn]
            simp only [show (28 : Word).toNat = 28 from rfl])
        · rw [if_neg ik,← List.getD_eq_getElem?_getD]
          exact e.rec_t ru kal kfit (by
            rcases Nat.lt_or_gt_of_ne ik with h|h
            · exact .inr (by omega)
            · exact .inl (by omega))
    · subst eq
      rw [List.getElem?_append_right (by rw [oldRecs_len]),oldRecs_len,Nat.sub_self]
      simp only [List.getElem?_cons_zero,Option.getD_some]
      have nr := a.new_rec e.st rfl rfl
      simp only [Option.isSome_none] at nr
      have kal : (recAddr l H.active H.top.recs.length).toNat % 8 = 0 := by rw [sn]; omega
      have kfit : (recAddr l H.active H.top.recs.length).toNat + 32 ≤ 2^24 := by
        rw [sn]; have := L.fit; have := L.room; omega
      refine e.rec_t nr kal kfit ?_
      rw [sn]
      rcases L.dout with h|h
      · exact .inr h
      · exact .inl (by have := L.room; omega)
  · rw [if_neg ja] at hk ⊢
    have room := a.here.real.room j lo hj
    have r0 := a.here.real.recs j lo hj k hk
    rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk] at r0
    have ru := a.rec_plain e.st rfl lo hj (by omega) r0 (.inl ja)
    have kn := rec_toNat (l := l) hj (Nat.le_of_lt (show k < capacity l j by omega))
    have fj := lists_fit hj
    have alj := lists_align (l := l) (j := j) (by omega)
    refine e.rec_t ru (by rw [kn]; omega) (by rw [kn]; omega) ?_
    rw [kn]
    rcases Nat.lt_or_gt_of_ne ja with h|h
    · have := lists_before (l := l) h (by have := L.hA; omega)
      have := lists_le (l := l) (i := j+1) (k := H.active) (by omega) (by omega)
      have := list_step (l := l) hj
      exact .inl (by have := L.dlo; omega)
    · have := lists_le (l := l) (i := H.active+1) (k := j) (by omega) (by omega)
      have := L.step; have := L.dhi; have := L.cap
      exact .inr (by omega)

theorem ofNat_ne {x y : ℕ} (hx : x < 128) (hy : y < 128) (ne : x ≠ y) :
    BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at this
  omega

theorem tagged_mem' {F : Frame} {j b : ℕ} {p : Word} (m : p ∈ tagged l F j b) :
    ∃ k, k < F.recs.length ∧ (F.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 b ∧ p = recAddr l j k := by
  rw [tagged,List.mem_map] at m
  obtain ⟨k,hk,e⟩ := m
  rw [List.mem_filter,List.mem_range] at hk
  exact ⟨k,hk.1,by simpa using hk.2,e.symm⟩

/-- Every bucket chain of both root children after the append. -/
theorem Appended.chains' (e : Appended l I H s u t li ri v d) {j : ℕ} (hj : j = 2 ∨ j = 3)
    {b : ℕ} (hb : b < 128) :
    ∃ d', LogHeads.Append.Chain t (cell l j b) (tagged l ((H.appended l li ri v).frame j) j b) d' := by
  have L := e.lay
  have a := e.mat
  have cl := LowerFrames.count_le l
  have hA := L.hA
  have c4 : 4 ≤ count l := count_ge l
  have hjc : j < count l := by omega
  have capj := cap23 l hj
  have fj := lists_fit hjc
  have alj := lists_align (l := l) (j := j) (by omega)
  have bl := e.label_lt
  have h28 : (28 : Word).toNat = 28 := rfl
  have roomA := L.room
  obtain ⟨d0,c⟩ := a.here.real.chains j hj b hb
  rw [e.upd]
  by_cases ja : j = H.active
  · subst ja
    rw [if_pos rfl,tagged_eq,tagIdx_appended,List.map_append]
    have cu := a.chains e.st rfl hj (.inr rfl) hb c
    by_cases bl' : b = H.label l v
    · subst bl'
      rw [if_pos (show BitVec.ofNat 32 (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)) =
        BitVec.ofNat 32 (H.label l v) from rfl)]
      rw [List.map_cons,List.map_nil,← tagged_eq]
      have cu' := a.chains e.st rfl hj (.inr rfl) bl e.chain
      exact ⟨_,(cu'.extend e.pending).keep e.out⟩
    · have nt : BitVec.ofNat 32 (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2)) ≠ BitVec.ofNat 32 b :=
        ofNat_ne bl hb (Ne.symm bl')
      rw [if_neg nt,List.map_nil,List.append_nil,← tagged_eq]
      refine ⟨d0,Chain.keep_word cu (fun q => q.toNat % 4 = 0 ∧ q.toNat ≠ d.toNat) ?_ ?_
        (fun q hq => e.kw' hq.1 hq.2)⟩
      · rw [cell_nat' hjc hb]
        refine ⟨by omega,?_⟩
        rcases e.dcase with ⟨_,q⟩|⟨i,_,il,q⟩
        · rw [q,cell_nat' hjc bl]; omega
        · rw [q,rec_off hjc (by omega) (by decide),h28]; omega
      · intro p mem
        obtain ⟨k,hk,tk,pe⟩ := tagged_mem' mem
        have rk : k < capacity l H.active := by have := L.room; exact Nat.lt_trans hk this
        rw [pe,rec_off hjc rk (by decide),h28]
        refine ⟨by omega,?_⟩
        rcases e.dcase with ⟨_,q⟩|⟨i,gi,il,q⟩
        · rw [q,cell_nat' hjc bl]; omega
        · rw [q,rec_off hjc (by omega) (by decide),h28]
          intro eq
          have ki : k = i := by omega
          subst ki
          have mi := List.mem_of_getLast? gi
          rw [tagIdx,List.mem_filter] at mi
          have ti : (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) := by
            simpa using mi.2
          exact ofNat_ne bl hb (Ne.symm bl') (ti.symm.trans tk)
  · rw [if_neg ja]
    have cu := a.chains e.st rfl hj (.inl ja) hb c
    have room := a.here.real.room j (by omega) hjc
    refine ⟨d0,Chain.keep_word cu (fun q => q.toNat % 4 = 0 ∧ (lists l j).toNat ≤ q.toNat ∧
      q.toNat < (lists l j).toNat + 72 * capacity l j) ?_ ?_ ?_⟩
    · rw [cell_nat' hjc hb]; refine ⟨by omega,by omega,by omega⟩
    · intro p mem
      obtain ⟨k,hk,_,pe⟩ := tagged_mem' mem
      rw [pe,rec_off hjc (by omega) (by decide),h28]
      refine ⟨by omega,by omega,by omega⟩
    · intro q ⟨q4,lo,hi⟩
      refine e.kw' q4 ?_
      have := L.dlo; have := L.dhi; have := L.cap; have := L.step
      rcases Nat.lt_or_gt_of_ne ja with h|h
      · have := lists_before (l := l) h (by omega)
        have := lists_le (l := l) (i := j+1) (k := H.active) (by omega) (by omega)
        have := list_step (l := l) hjc
        omega
      · have := lists_le (l := l) (i := H.active+1) (k := j) (by omega) (by omega)
        omega

/-- Phase rule 6 at a root child, logical side: after the match, the store of the new record and
a successful indexed append, the machine shows `H.appended`. -/
theorem Appended.realizes (e : Appended l I H s u t li ri v d) :
    Realizes l I (H.appended l li ri v) t := by
  have a := e.mat
  have L := e.lay
  have r := a.here.real
  refine ⟨fun j lo hj => e.static lo hj,?_,?_,?_,?_,?_,fun j lo hj k hk => e.recs' lo hj hk,
    fun j hj b hb => e.chains' hj hb,?_,?_,e.regs'⟩
  · intro j lo hj
    rw [e.word hj (off := 4) (by decide) (by decide),e.upd]
    split_ifs with q
    · subst q; rw [appended_len]; exact a.finish_active e.st rfl
    · exact (a.finish_other e.st rfl hj q).trans (r.finish j lo hj)
  · intro j lo hj
    rw [e.word hj (off := 24) (by decide) (by decide),a.word24 e.st rfl hj 24 (by decide),
      r.step j lo hj,e.upd]
    split_ifs with q
    · subst q; rfl
    · rfl
  · intro j lo hj
    rw [e.word hj (off := 28) (by decide) (by decide),a.word24 e.st rfl hj 28 (by decide),
      r.cur j lo hj,e.upd]
    split_ifs with q
    · subst q; rfl
    · rfl
  · intro j lo hj
    rw [e.upd]
    split_ifs with q
    · subst q; rw [appended_len]; exact L.room
    · exact r.room j lo hj
  · rw [e.upd,if_neg (by have := L.two; omega)]; exact r.root
  · intro f hf k hk
    exact (e.triple_keep hf hk).trans ((a.source_keep e.st rfl hf hk).trans (r.triples f hf k hk))
  · exact e.tree.trans (e.st.tree.trans r.tree)

end Append

end Alias29.U2752.LogHeap.Logical
