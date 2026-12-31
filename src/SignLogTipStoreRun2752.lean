import SignLogMatchedWalk2752

/-!
The store, twin scan and END update after a reduced tip draw at a frame that already holds `n`
records (cost plan H3, machine side). `SignLogTipSave2752.save_new` covers the vacant frame
(`n = 0`, nonce zero, modulus one); here every count and modulus is allowed.

* `stored_mem`: the four dwords the store routine writes, for any state.
* `Pending l a n t`: a parsed tip reply `a` (`Tip.Parsed`) at the store word with the frame's
  START aligned, `n` records between START and END, the node frame below START, mode zero and a
  parent that is not the root.
* `Pending.layout`: the twin-scan layout of the stored state, with `n` earlier records.
* `tip_scan`: on the installed image, from the store word, at most `7n+30` steps and no call to a
  state `z`; `restore (stored t) z` satisfies `OwnerMatched.Scanned` for the stored state.
* `TipStored t z a n tw` is the exit as a memory and register specification: registers outside
  `x1 :: HT3.Matched.changed` kept, START kept, END advanced by 32, the new record (low limb,
  `Tip.high l a`, links `x17, 0`, label `TopHash.residue` of the parent modulus, flag of `tw`),
  a twin `tw < n` whose +24 dword is flagged, every other dword at or above 0x2060 kept apart from
  the frame's first dword, the new slot and the twin cell, the tree word kept, x8 on the new slot
  and x16 one slot past it.
  `TipTwin t l a n tw`: `tw` is the first earlier slot with the reply's two limbs.
* `tip_stored`: `tip_scan` with that exit, and the exit word `TopSeek.loc (seekPC l) 18`.

Hypotheses: the fields of `Pending` and `0x2060 ≤ x4`. Jointly satisfiable: the vacant tip of
`save_new` satisfies all of them with `n = 0`.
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
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

open LogHeads (Agree)

theorem scan_new_paid (oracle : Hash) (pc : s.pc = loc (seekPC l) (matched l+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle (stop l) s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle (stop l) s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      Steps image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      OwnerMatched.Scanned (seekPC l) (matched l) s t n := by
  let base := loc (seekPC l) (matched l+43)
  let xs := TopTwins.code.take 11
  have localCode : TopTwins.ScanAt (slice base xs) base :=
    slice_at (by unfold base; cases l <;> decide) (by unfold base; cases l <;> decide)
      (by unfold base xs; cases l <;> decide)
  have placed : TopTwins.ScanAt image base := by
    unfold base
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ a : MachineState, base.toNat ≤ a.pc.toNat →
      a.pc.toNat < base.toNat + 4 * xs.length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    unfold base xs at band
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared localCode pc
  obtain ⟨p,q⟩ := (slice_run placed clear loop).2.sound oracle
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (seekPC l) (matched l+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (Tip.site l) pos frame
  have ok : Walk.test (tailBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  obtain ⟨finish,done⟩ := (Walk.transfer l (tail_old l) (tail_new l) ok steps (charge_le' _))
  rw [kept .x7 (by decide)] at done finish
  obtain ⟨r,c⟩ := done.sound oracle
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,p.trans r,q.trans c,bound,((slice_run placed clear loop).1.trans finish),by rw [w.pc,kept .x7 (by decide)],
    kept.trans w.regs (fun _ h => h) (by decide),?_,?_,?_,u,out,w.regs _ (by decide),?_⟩
  · rw [w.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,kept .x4 (by decide),if_neg hz]

#print axioms scan_new_paid

end Alias29.U2752.SignerLog.Scan.PathWindow.Matched

namespace Alias29.U2752.SignerLog.Scan.PathWindow.TipStore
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
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (stored slot start)
open TopTwins (charge)
open LogHeads (Agree)
open Matched (restore restore_agree scanned_restore scan_new charge_le')
variable {l : Layer} {t z : MachineState} {n : Nat} {a : BitVec 256} {h : Hash}

/-- The four dwords of the new record, for any state at the store word. -/
theorem stored_mem (t : MachineState) (x : Word) :
    (stored t (codeBase l)).getMem x =
       if x = slot t + 24 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 24)) 0
           ((TopHash.residue (TopHash.modulus t) (t.getReg .x13) (t.getReg .x14)).truncate 32))
           1 ((0 : Word).truncate 32)
       else if x = slot t + 16 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 16)) 0
           ((t.getReg .x17).truncate 32)) 1 ((t.getReg .x18).truncate 32)
       else if x = slot t + 8 then t.getReg .x15
       else if x = slot t then t.getReg .x13
       else t.getMem x := by
  simp only [stored,SymState.toState_getMem,TopHash.store.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,UnOp.eval,BinOp.eval,BitVec.add_zero]
  rfl

theorem stored_regs (t : MachineState) :
    RegsPreserved [.x8,.x9,.x16,.x19] t (stored t (codeBase l)) :=
  SymState.regsPreserved rfl t _

/-- A reduced tip reply at the store word of a frame holding `n` records. -/
structure Pending (l : Layer) (a : BitVec 256) (n : Nat) (t : MachineState) : Prop where
  parsed : Tip.Parsed l t a
  batch : t.getReg .x7 = 0
  space : TopHash.Space t
  before : (t.getReg .x4).toNat + 64 ≤ (start t).toNat
  aligned : (start t).toNat % 8 = 0
  count : (start t).toNat + 32*n = (slot t).toNat
  deep : TopHash.parent t ≠ t.getReg .x6

theorem Pending.layout (p : Pending l a n t) : TopTwins.Layout (stored t (codeBase l)) n := by
  let v := stored t (codeBase l)
  have regs := stored_regs (l := l) t
  have f : v.getReg .x8 = slot t := rfl
  have c : v.getReg .x16 = start t := rfl
  have frame : v.getReg .x4 = t.getReg .x4 := regs _ (by decide)
  have := p.before
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [c]; exact p.aligned
  · rw [c,f]; exact p.count
  · rw [f]; exact p.space.dest.hi
  · rw [frame]; exact p.space.nodeFrame.align
  · rw [frame,c]; omega

theorem Pending.pc (p : Pending l a n t) : t.pc = codeBase l + 236 :=
  p.parsed.pc.trans (by cases l <;> rfl)

/-- The store site, the twin scan and the END update on the installed image. -/
theorem tip_scan_paid (h : Hash) (p : Pending l a n t) :
    ∃ z k, Prefix image h (stop l) t z k ∧ TracePrefix h (stop l) t z k [] ∧ k ≤ 7*n+30 ∧
      FixedSegment image h (Eq z) t 0 (7*n+45) ∧
      OwnerMatched.Scanned (seekPC l) (matched l) (stored t (codeBase l))
        (restore (stored t (codeBase l)) z) n ∧
      Agree (restore (stored t (codeBase l)) z) z := by
  obtain ⟨run,quiet,A⟩ := LogHeads.StoreSite.store_plain p.space p.pc p.deep
  obtain ⟨x,y⟩ := quiet.sound h
  have regs := stored_regs (l := l) t
  have pc' : (LogHeads.newNext l (TopHash.headed t (codeBase l))).pc = loc (seekPC l) (matched l + 43) := by
    rw [A.pc]; cases l <;> rfl
  obtain ⟨z,k,last,trace,bound,scan,done⟩ := Matched.scan_new_paid h pc' (layout_agree A p.layout)
  have := charge_le' ((LogHeads.newNext l (TopHash.headed t (codeBase l))).getReg .x7)
  refine ⟨z,_,x.trans last,y.trans trace,by omega,?_,scanned_restore A done,restore_agree _ z⟩
  exact (FixedSegment.steps (run.trans scan) (FixedSegment.next (h := h) (post := Eq z) rfl)).weaken
    le_rfl (by omega)

#print axioms tip_scan_paid

theorem tip_scan (h : Hash) (p : Pending l a n t) :
    ∃ z k, Prefix image h (stop l) t z k ∧ TracePrefix h (stop l) t z k [] ∧ k ≤ 7*n+30 ∧
      OwnerMatched.Scanned (seekPC l) (matched l) (stored t (codeBase l))
        (restore (stored t (codeBase l)) z) n ∧
      Agree (restore (stored t (codeBase l)) z) z := by
  obtain ⟨z,k,p',q,b,_,r⟩ := tip_scan_paid h p
  exact ⟨z,k,p',q,b,r⟩

#print axioms tip_scan

/-- The first earlier slot holding the reply's two limbs, or none. -/
def equal (l : Layer) (t : MachineState) (a : BitVec 256) (i : Nat) : Prop :=
  t.getMem (HT3.Matched.old t i) = a.extractLsb' 0 64 ∧
    t.getMem (HT3.Matched.old t i + 8) = Tip.high l a

def TipTwin (l : Layer) (t : MachineState) (a : BitVec 256) (n : Nat) : Option Nat → Prop
  | none => ∀ i < n, ¬ equal l t a i
  | some i => i < n ∧ (∀ j < i, ¬ equal l t a j) ∧ equal l t a i

/-- What the machine leaves after a tip store with `n` earlier records and twin `tw`. -/
structure TipStored (l : Layer) (t z : MachineState) (a : BitVec 256) (n : Nat) (tw : Option Nat) : Prop where
  regs : RegsPreserved (.x1 :: HT3.Matched.changed) t z
  veto : z.getReg .x26 = if tw.isSome then 1 else t.getReg .x26
  startEq : start z = start t
  endEq : (slot z).toNat = (slot t).toNat + 32
  lo : z.getMem (slot t) = a.extractLsb' 0 64
  hi : z.getMem (slot t + 8) = Tip.high l a
  left : extractWord32 (z.getMem (slot t + 16)) 0 = (t.getReg .x17).truncate 32
  right : extractWord32 (z.getMem (slot t + 16)) 1 = 0
  label : extractWord32 (z.getMem (slot t + 24)) 0 =
    (TopHash.residue (TopHash.modulus t) (a.extractLsb' 0 64) (Tip.middle l a)).truncate 32
  newFlag : extractWord32 (z.getMem (slot t + 24)) 1 = if tw.isSome then 1 else 0
  twinLt : ∀ i, tw = some i → i < n
  twin : ∀ i, tw = some i →
    z.getMem (HT3.Matched.old t i + 24) = TopTwins.flag (t.getMem (HT3.Matched.old t i + 24))
  keep : ∀ x : Word, (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat) → x ≠ t.getReg .x4 →
    (x.toNat < (slot t).toNat ∨ (slot t).toNat + 32 ≤ x.toNat) →
    (∀ i, tw = some i → x ≠ HT3.Matched.old t i + 24) → z.getMem x = t.getMem x
  tree : z.getMem 0x2008 = t.getMem 0x2008
  record : z.getReg .x8 = slot t
  cursor : z.getReg .x16 = slot t + 32

private theorem ne_nat {x y : Word} (e : x.toNat ≠ y.toNat) : x ≠ y := fun q => e (congrArg BitVec.toNat q)

/-- `TipStored` reads memory, x4 and the registers it names; it survives a change of x1 and x9. -/
theorem TipStored.agree {r : MachineState} {tw : Option Nat} (st : TipStored l t r a n tw)
    (A : Agree r z) : TipStored l t z a n tw := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have m' (x : Word) := A.getMem x
  refine ⟨fun x hx => ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,st.twinLt,fun i e => ?_,fun x lo nx gap tw' => ?_,?_,?_,?_⟩
  · have h1 : x ≠ .x1 := fun e => hx (e ▸ List.mem_cons_self)
    have h9 : x ≠ .x9 := fun e => hx (e ▸ by decide)
    exact (A.regs x h1 h9).trans (st.regs x hx)
  · rw [A.regs .x26 (by decide) (by decide)]; exact st.veto
  · unfold TopHash.start; rw [e4,m']; exact st.startEq
  · unfold TopHash.slot; rw [e4,m']; exact st.endEq
  · rw [m']; exact st.lo
  · rw [m']; exact st.hi
  · rw [m']; exact st.left
  · rw [m']; exact st.right
  · rw [m']; exact st.label
  · rw [m']; exact st.newFlag
  · rw [m']; exact st.twin i e
  · rw [m']; exact st.keep x lo nx gap tw'
  · rw [m']; exact st.tree
  · rw [A.regs .x8 (by decide) (by decide)]; exact st.record
  · rw [A.regs .x16 (by decide) (by decide)]; exact st.cursor

/-- The tip store with its exit: the resume word, the new record and the first twin. -/
theorem tip_stored_paid (h : Hash) (p : Pending l a n t) (low : 0x2060 ≤ (t.getReg .x4).toNat) :
    ∃ z k tw, Prefix image h (stop l) t z k ∧ TracePrefix h (stop l) t z k [] ∧ k ≤ 7*n+30 ∧
      FixedSegment image h (Eq z) t 0 (7*n+45) ∧
      z.pc = loc (seekPC l) 18 ∧ TipStored l t z a n tw ∧ TipTwin l t a n tw := by
  obtain ⟨z,k,run,trace,bound,paid,d,A⟩ := tip_scan_paid h p
  let v := stored t (codeBase l)
  let r := restore v z
  have vr := stored_regs (l := l) t
  have hv4 : v.getReg .x4 = t.getReg .x4 := vr _ (by decide)
  have hv7 : v.getReg .x7 = t.getReg .x7 := vr _ (by decide)
  have hv13 : v.getReg .x13 = a.extractLsb' 0 64 := (vr _ (by decide)).trans p.parsed.lo
  have hv15 : v.getReg .x15 = Tip.high l a := (vr _ (by decide)).trans p.parsed.hi
  have e4 : r.getReg .x4 = t.getReg .x4 := (d.regs .x4 (by decide)).trans hv4
  have vm := stored_mem (l := l) t
  have small : MEMORY_BYTES < 2^64 := by decide
  have hS := p.before
  have hE := p.count
  have hM := p.space.dest.hi
  have s8 : (slot t + 8).toNat = (slot t).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt (by change (slot t).toNat + 8 < 2^64; omega)]; rfl
  have s16 : (slot t + 16).toNat = (slot t).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (by change (slot t).toNat + 16 < 2^64; omega)]; rfl
  have s24 : (slot t + 24).toNat = (slot t).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by change (slot t).toNat + 24 < 2^64; omega)]; rfl
  have oldN (i : Nat) (hi : i < n) : (HT3.Matched.old t i).toNat = (start t).toNat + 32*i := by
    rw [HT3.Matched.old,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have old8 (i : Nat) (hi : i < n) : (HT3.Matched.old t i + 8).toNat = (start t).toNat + 32*i + 8 := by
    have := oldN i hi
    rw [BitVec.toNat_add_of_lt (by change (HT3.Matched.old t i).toNat + 8 < 2^64; omega),this]; rfl
  have old24 (i : Nat) (hi : i < n) : (HT3.Matched.old t i + 24).toNat = (start t).toNat + 32*i + 24 := by
    have := oldN i hi
    rw [BitVec.toNat_add_of_lt (by change (HT3.Matched.old t i).toNat + 24 < 2^64; omega),this]; rfl
  have vkeep (x : Word) (gap : x.toNat < (slot t).toNat ∨ (slot t).toNat + 32 ≤ x.toNat) :
      v.getMem x = t.getMem x := by
    rw [vm x,if_neg (ne_nat (by rw [s24]; omega)),if_neg (ne_nat (by rw [s16]; omega)),
      if_neg (ne_nat (by rw [s8]; omega)),if_neg (ne_nat (by omega))]
  have twin_iff (i : Nat) (hi : i < n) :
      TopTwins.Twin v (TopTwins.slot v i) ↔ equal l t a i := by
    have := oldN i hi
    have := old8 i hi
    rw [TopTwins.Twin,show TopTwins.slot v i = HT3.Matched.old t i from rfl,
      vkeep _ (.inl (by omega)),vkeep _ (.inl (by omega)),hv13,hv15]
    rfl
  obtain ⟨u,out,x26,mem⟩ := d.scan
  have mk0 : v.getReg .x8 = slot t := rfl
  obtain ⟨tw,hx26,hslot,htwin,hother,spec,lt⟩ : ∃ tw : Option Nat,
      u.getReg .x26 = (if tw.isSome then 1 else t.getReg .x26) ∧
      u.getMem (slot t + 24) =
        (if tw.isSome then TopTwins.flag (v.getMem (slot t + 24)) else v.getMem (slot t + 24)) ∧
      (∀ j, tw = some j →
        u.getMem (HT3.Matched.old t j + 24) = TopTwins.flag (v.getMem (HT3.Matched.old t j + 24))) ∧
      (∀ x, x ≠ slot t + 24 → (∀ j, tw = some j → x ≠ HT3.Matched.old t j + 24) →
        u.getMem x = v.getMem x) ∧
      TipTwin l t a n tw ∧ (∀ j, tw = some j → j < n) := by
    rcases out with ⟨miss,reg,same⟩ | ⟨j,hj,miss,hit,mark⟩
    · refine ⟨none,?_,?_,?_,?_,?_,?_⟩
      · rw [reg]; exact vr _ (by decide)
      · rw [same]; rfl
      · intro j e; simp at e
      · intro x _ _; exact same x
      · intro i hi eq; exact miss i hi ((twin_iff i hi).mpr eq)
      · intro j e; simp at e
    · have mk : ∀ x, u.getMem x =
          if x = slot t + 24 then TopTwins.flag (v.getMem (slot t + 24))
          else if x = HT3.Matched.old t j + 24 then TopTwins.flag (v.getMem (HT3.Matched.old t j + 24))
          else v.getMem x := mark.2
      have ne : HT3.Matched.old t j + 24 ≠ slot t + 24 := ne_nat (by rw [old24 j hj,s24]; omega)
      refine ⟨some j,?_,?_,?_,?_,⟨hj,?_,?_⟩,?_⟩
      · rw [mark.1]; rfl
      · rw [mk,if_pos rfl]; rfl
      · intro j' e; cases e; rw [mk,if_neg ne,if_pos rfl]
      · intro x h1 h2; rw [mk,if_neg h1,if_neg (h2 j rfl)]
      · intro i hi eq; exact miss i hi ((twin_iff i (by omega)).mpr eq)
      · exact (twin_iff j hj).mp hit
      · intro j' e; cases e; exact hj
  have x4lt : (t.getReg .x4).toNat < (slot t).toNat := by omega
  have away (x : Word) (hx : x ≠ t.getReg .x4) : x ≠ v.getReg .x4 := by rw [hv4]; exact hx
  have notTwin (x : Word) (hx : (slot t).toNat ≤ x.toNat) : ∀ j, tw = some j → x ≠ HT3.Matched.old t j + 24 := by
    intro j e; have hj := lt j e; have := old24 j hj; exact ne_nat (by omega)
  have atSlot (d' : Word) (hd : (slot t + d').toNat = (slot t).toNat + d'.toNat) (hd' : d'.toNat < 24) :
      r.getMem (slot t + d') = v.getMem (slot t + d') := by
    rw [mem _ (away _ (ne_nat (by rw [hd]; omega))),hother _ (ne_nat (by rw [hd,s24]; omega))
      (notTwin _ (by rw [hd]; omega))]
  have st : TipStored l t r a n tw := by
    refine ⟨(vr.trans d.regs (by decide) (by decide)),?_,?_,?_,?_,?_,?_,?_,?_,?_,lt,?_,?_,?_,?_,?_⟩
    · rw [x26,hx26]
    · have eq := d.start
      rw [hv4,vkeep _ (.inl x4lt)] at eq
      unfold TopHash.start
      rw [e4,eq]
    · have eq := d.newEnd
      rw [hv4,mk0] at eq
      unfold TopHash.slot
      rw [e4,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
      exact eq
    · have z0 : slot t + (0 : Word) = slot t := by simp
      have := atSlot 0 (by simp) (by decide)
      rw [z0] at this
      rw [this,vm,if_neg (ne_nat (by rw [s24]; omega)),if_neg (ne_nat (by rw [s16]; omega)),
        if_neg (ne_nat (by rw [s8]; omega)),if_pos rfl]
      exact p.parsed.lo
    · rw [atSlot 8 s8 (by decide),vm,if_neg (ne_nat (by rw [s24,s8]; omega)),
        if_neg (ne_nat (by rw [s16,s8]; omega)),if_pos rfl]
      exact p.parsed.hi
    · rw [atSlot 16 s16 (by decide),vm,if_neg (ne_nat (by rw [s24,s16]; omega)),if_pos rfl,
        (WordMem.extractWord32_replaceWord32_other _ _).2,(WordMem.extractWord32_replaceWord32_same _ _).1]
    · rw [atSlot 16 s16 (by decide),vm,if_neg (ne_nat (by rw [s24,s16]; omega)),if_pos rfl,
        (WordMem.extractWord32_replaceWord32_same _ _).2,p.parsed.right]
      rfl
    · rw [mem _ (away _ (ne_nat (by rw [s24]; omega))),hslot,vm,if_pos rfl,p.parsed.lo,p.parsed.mid]
      cases tw <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,if_false,if_true] <;>
        first
        | rw [(TopTwins.flag_halves _).1,(WordMem.extractWord32_replaceWord32_other _ _).2,
            (WordMem.extractWord32_replaceWord32_same _ _).1]
        | rw [(WordMem.extractWord32_replaceWord32_other _ _).2,(WordMem.extractWord32_replaceWord32_same _ _).1]
    · rw [mem _ (away _ (ne_nat (by rw [s24]; omega))),hslot]
      cases tw <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,if_false,if_true]
      · rw [vm,if_pos rfl,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl
      · exact (TopTwins.flag_halves _).2
    · intro i e
      have hi := lt i e
      have := old24 i hi
      rw [mem _ (away _ (ne_nat (by omega))),htwin i e,vkeep _ (.inl (by omega))]
    · intro x lo nx gap tw'
      rw [mem _ (away _ nx),hother _ (ne_nat (by rw [s24]; omega)) tw',vkeep _ gap]
    · have := p.space.nodeFrame.lo
      rw [mem _ (away _ (ne_nat (by change 0x2008 ≠ _; omega))),
        hother _ (ne_nat (by rw [s24]; change 0x2008 ≠ _; omega))
          (fun j e => ne_nat (by have hj := lt j e; have := old24 j hj; change 0x2008 ≠ _; omega)),
        vkeep _ (.inl (by change 0x2008 < _; omega))]
    · exact (d.regs .x8 (by decide)).trans mk0
    · rw [d.cursor,hv7,p.batch,if_pos rfl,mk0]
  refine ⟨z,k,tw,run,trace,bound,paid,?_,st.agree A,spec⟩
  have zr : z.pc = r.pc := rfl
  rw [zr,d.pc,OwnerMatched.destination,hv7,p.batch,if_pos rfl]

#print axioms tip_stored_paid

theorem tip_stored (h : Hash) (p : Pending l a n t) (low : 0x2060 ≤ (t.getReg .x4).toNat) :
    ∃ z k tw, Prefix image h (stop l) t z k ∧ TracePrefix h (stop l) t z k [] ∧ k ≤ 7*n+30 ∧
      z.pc = loc (seekPC l) 18 ∧ TipStored l t z a n tw ∧ TipTwin l t a n tw := by
  obtain ⟨z,k,tw,p',q,b,_,r⟩ := tip_stored_paid h p low
  exact ⟨z,k,tw,p',q,b,r⟩

#print axioms tip_stored

end Alias29.U2752.SignerLog.Scan.PathWindow.TipStore
