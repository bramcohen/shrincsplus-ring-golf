import SignLogAppendSite2752
import SignRouteTipSlot
import SignLogSlice2752
import SignLogSegments2752

/-!
The lower entry store (`TopHash.store`, 18 words) ends at the append word `appendPC l`. That word
is the only one of the 18 that differs between the earlier image and the installed image.

* `TopHash.storeHead`: the first 17 words, identical in both images; `headed` is their result.
* `stored_eq`: in the earlier image the 18-word result is the append-word step applied to
  `headed` (by determinism of `Steps`).
* `store_new`: in the installed image, below depth one (`TopHash.parent s ≠ s.getReg .x6`),
  the same entry runs 17 + 5 = 22 steps (37 cycles, against 18 and 33) to a state that agrees with
  `stored s (codeBase l)` except on x1 and x9 (`LogHeads.Agree`).

Hypotheses: `Space s` (the same as the earlier store), the entry pc, and the parent test. They
are jointly satisfiable: any state the earlier store lemma accepts whose parent is not the root.
-/

namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

abbrev storeHead.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x4))
  let e1 : E := (.un (.ld .wu 4) e0)
  let e2 : E := (.bin .add (.reg .x4) (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 4) e3)
  let e5 : E := (.bin .add e4 (.c 8#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.un (.ld .wu 4) e6)
  let e8 : E := (.bin .remu (.c 0xffffffffffffffff#64) e7)
  let e9 : E := (.bin .add e8 (.c 1#64))
  let e10 : E := (.bin .remu e9 e7)
  let e11 : E := (.bin .mul e10 (.reg .x14))
  let e12 : E := (.bin .remu (.reg .x13) e7)
  let e13 : E := (.bin .add e11 e12)
  let e14 : E := (.bin .remu e13 e7)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e7, r16 := e14, r19 := e12 }, [(⟨(some e1), 24#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add e1 (.c 24#64))) e14) (.c 0#64))), (⟨(some e1), 16#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add e1 (.c 16#64))) (.reg .x17)) (.reg .x18))), (⟨(some e1), 8#64⟩, (.reg .x15)), (⟨(some e1), 0#64⟩, (.reg .x13))], [.valid ⟨(some e1), 28#64⟩ 4, .valid ⟨(some e1), 24#64⟩ 4, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 16#64⟩, .align8 e4, .valid ⟨(some e4), 12#64⟩ 4, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 16#64⟩, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some e1), 20#64⟩ 4, .align8 e1, .valid ⟨(some e1), 16#64⟩ 4, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.c 0x1044#64), .fuel, 17, 32⟩
theorem storeHead : (symRun {noAlias := true} ((code.drop 59).take 17) 4096 17) = some storeHead.res := by rfl

def headed (s : MachineState) (b : Word) := storeHead.res.st.toState s (b+304)

variable {s : MachineState} {im : Image} {base : Word}

private theorem separate' {p q : Word} (hp : Span p 64) (hq : Span q 32)
    (ord : p.toNat + 64 ≤ q.toNat) (i j : Word) (hi : i.toNat < 64) (hj : j.toNat < 32) :
    p + i ≠ q + j := by
  have hpEnd := hp.hi
  have hqEnd := hq.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  intro h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_add_of_lt (by omega), BitVec.toNat_add_of_lt (by omega)] at eq
  omega

theorem Space.validHead (space : Space s) : storeHead.res.obligs s := by
  simp only [Result.obligs, storeHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, UnOp.eval,
    BinOp.eval, LoadKind.fromWord]
  have n := separate' space.nodeFrame space.dest space.nodeBefore
  have p := separate' space.parentFrame space.dest space.parentBefore
  have nv := space.nodeFrame.valid
  have pv := space.parentFrame.valid
  have dv := space.dest.valid
  refine ⟨dv 28 4 ?_ ?_ ?_, dv 24 4 ?_ ?_ ?_,
    p 8 0 ?_ ?_, p 8 8 ?_ ?_, p 8 16 ?_ ?_, space.parentFrame.align, pv 12 4 ?_ ?_ ?_,
    n 16 0 ?_ ?_, n 16 8 ?_ ?_, n 16 16 ?_ ?_, nv 20 4 ?_ ?_ ?_,
    dv 20 4 ?_ ?_ ?_, space.dest.align, dv 16 4 ?_ ?_ ?_, dv 8 8 ?_ ?_ ?_, dv 0 8 ?_ ?_ ?_,
    space.nodeFrame.align, nv 4 4 ?_ ?_ ?_⟩ <;> decide

theorem Space.head (space : Space s) (block : CodeAt im (base+236) ((code.drop 59).take 17))
    (pc : s.pc = base+236) : Steps im s 17 32 (headed s base) := by
  have run := symRun_reloc storeHead rfl block s pc space.validHead
  rw [bv_reloc_off _ _ _ 304 (by simp [storeHead.res, E.eval])] at run
  exact run

theorem headed_regs (s : MachineState) (b : Word) :
    RegsPreserved [.x8,.x9,.x16,.x19] s (headed s b) := SymState.regsPreserved rfl s _

theorem headed_pc (s : MachineState) (b : Word) : (headed s b).pc = b + 304 := by
  rfl

theorem headed_mem (space : Space s) (b : Word) (d : Word) (hd : d.toNat < 64) :
    (headed s b).getMem (s.getReg .x4 + d) = s.getMem (s.getReg .x4 + d) := by
  have n := separate' space.nodeFrame space.dest space.nodeBefore d
  simp only [headed,SymState.toState_getMem,storeHead.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,UnOp.eval,BinOp.eval,BitVec.add_zero]
  have e : LoadKind.wu.fromWord (s.getMem (s.getReg .x4)) 4 = slot s := rfl
  have z0 : s.getReg .x4 + d ≠ slot s := by simpa using n 0 hd (by decide)
  rw [e]
  have z24 : s.getReg .x4 + d ≠ slot s + 24#64 := n 24 hd (by decide)
  have z16 : s.getReg .x4 + d ≠ slot s + 16#64 := n 16 hd (by decide)
  have z8 : s.getReg .x4 + d ≠ slot s + 8#64 := n 8 hd (by decide)
  simp only [z24,z16,z8,z0,if_false,ite_false]

end Alias29.U2752.TopHash

namespace Alias29.U2752.LogHeads.StoreSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (codeBase site)
open TopHash (headed stored Space)
open SignerLog.Scan.PathWindow (Quiet slice slice_at slice_run)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {s : MachineState}

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps.det {im : Image} {s t t' : MachineState}
    {k c c' : Nat} (a : Steps im s k c t) (b : Steps im s k c' t') : t = t' := by
  induction a generalizing c' with
  | refl => cases b; rfl
  | @step s u t i n c f e rest ih =>
    cases b with
    | @step _ u' _ i' _ c2 f' e' rest' =>
      rw [f] at f'
      cases Option.some.inj f'
      rw [e] at e'
      cases Option.some.inj e'
      exact ih rest'

theorem head_old (l : Layer) : CodeAt Signer.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem head_new (l : Layer) : CodeAt SignerLog.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem append_at (l : Layer) : codeBase l + 304 = appendPC l := by
  cases l <;> decide

theorem parent_bridge (w : MachineState) (al : (w.getReg .x4).toNat % 8 = 0)
    (fit : (w.getReg .x4).toNat + 64 < 2^64) : Append.parent w = TopHash.parent w := by
  have a : alignToDword (w.getReg .x4 + 20) = w.getReg .x4 + 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by change _ + 20 < _; omega),
      BitVec.toNat_add_of_lt (by change _ + 16 < _; omega)]
    change _ + 20 - (_ + 20) % 8 = _ + 16
    omega
  have o : byteOffset (w.getReg .x4 + 20) / 4 = 1 := by
    unfold byteOffset
    rw [BitVec.toNat_and,BitVec.toNat_add_of_lt (by change _ + 20 < _; omega)]
    change ((w.getReg .x4).toNat + 20 &&& (2^3-1)) / 4 = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold Append.parent Append.pointer TopHash.parent
  rw [MachineState.getWord32,a,o]

theorem headed_x4 (s : MachineState) (b : Word) : (headed s b).getReg .x4 = s.getReg .x4 :=
  TopHash.headed_regs s b .x4 (by decide)

theorem headed_valid (space : Space s) (b : Word) :
    accessValid ((headed s b).getReg .x4) 4 = true := by
  rw [headed_x4,← BitVec.add_zero (s.getReg .x4)]
  exact space.nodeFrame.valid 0 4 (by decide) (by decide) (by decide)

/-- The earlier image: the 18-word store is the 17-word head and the append-word load. -/
theorem stored_eq (space : Space s) (pc : s.pc = codeBase l + 236) :
    oldNext l (headed s (codeBase l)) = stored s (codeBase l) := by
  have hp : (headed s (codeBase l)).pc = appendPC l := (TopHash.headed_pc _ _).trans (append_at l)
  exact Steps.det ((space.head (head_old l) pc).trans (step_old hp (headed_valid space _)))
    (space.steps_shared (site l).pair pc)

/-- The installed image below depth one: 22 steps to a state that agrees with the earlier
store result except on x1 and x9. -/
theorem store_new (space : Space s) (pc : s.pc = codeBase l + 236)
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    Steps SignerLog.image s 22 37 (newNext l (headed s (codeBase l))) ∧
      Agree (stored s (codeBase l)) (newNext l (headed s (codeBase l))) := by
  have hp : (headed s (codeBase l)).pc = appendPC l := (TopHash.headed_pc _ _).trans (append_at l)
  have small : MEMORY_BYTES < 2^64 := by decide
  have hi := space.nodeFrame.hi
  have v20 : accessValid ((headed s (codeBase l)).getReg .x4 + 20) 4 = true := by
    rw [headed_x4]
    exact space.nodeFrame.valid 20 4 (by decide) (by decide) (by decide)
  have deep' : Append.parent (headed s (codeBase l)) ≠ (headed s (codeBase l)).getReg .x6 := by
    rw [parent_bridge _ (by rw [headed_x4]; exact space.nodeFrame.align)
      (by rw [headed_x4]; omega)]
    have pe : TopHash.parent (headed s (codeBase l)) = TopHash.parent s := by
      unfold TopHash.parent
      rw [headed_x4,TopHash.headed_mem space _ 16 (by decide)]
    rw [pe,TopHash.headed_regs s _ .x6 (by decide)]
    exact deep
  refine ⟨(space.head (head_new l) pc).trans (step_new hp v20 (headed_valid space _) deep'),?_⟩
  rw [← stored_eq space pc]
  exact agree l _


theorem Quiet.join {im : Image} {cut : MachineState → Prop} {s t u : MachineState} {k m : Nat}
    (a : Quiet im cut s t k) (b : Quiet im cut t u m) : Quiet im cut s u (k+m) := by
  induction a with
  | refl => rw [Nat.zero_add]; exact b
  | step go op step _ ih => rw [Nat.add_right_comm]; exact .step go op step (ih b)

def jalWord (l : Layer) : BitVec 32 := LowerFrames.choose l 0x0cc000ef 0xdb8ff0ef 0xab5fe0ef

theorem jal_site (l : Layer) : CodeAt SignerLog.image (appendPC l) [jalWord l] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem call_slice {w : MachineState} (pc : w.pc = appendPC l) :
    Steps (slice (appendPC l) [jalWord l]) w 1 1 (appending l w) := by
  have here : CodeAt (slice (appendPC l) [jalWord l]) (appendPC l) [jalWord l] :=
    slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
  cases l with
  | ht0 =>
    refine Append.one (m := .jal .x1 (0x3c54 - appendPC .ht0))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  | ht1 =>
    refine Append.one (m := .jal .x1 (0x3c54 - appendPC .ht1))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  | ht2 =>
    refine Append.one (m := .jal .x1 (0x3c54 - appendPC .ht2))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl

/-- `store_new` with the run free of stop states. -/
theorem store_plain (space : Space s) (pc : s.pc = codeBase l + 236)
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    Steps SignerLog.image s 22 37 (newNext l (headed s (codeBase l))) ∧
      Quiet SignerLog.image (SignerLog.Scan.TargetStages.stop l) s
        (newNext l (headed s (codeBase l))) 22 ∧
      Agree (stored s (codeBase l)) (newNext l (headed s (codeBase l))) := by
  have hp : (headed s (codeBase l)).pc = appendPC l := (TopHash.headed_pc _ _).trans (append_at l)
  have small : MEMORY_BYTES < 2^64 := by decide
  have hi := space.nodeFrame.hi
  let w := headed s (codeBase l)
  have v20 : accessValid ((appending l w).getReg .x4 + 20) 4 = true := by
    rw [appending_x4,headed_x4]
    exact space.nodeFrame.valid 20 4 (by decide) (by decide) (by decide)
  have v4 : accessValid ((appending l w).getReg .x4) 4 = true := by
    rw [appending_x4]; exact headed_valid space _
  have deep' : Append.parent (appending l w) ≠ (appending l w).getReg .x6 := by
    rw [parent_appending,appending_x6]
    rw [parent_bridge _ (by rw [headed_x4]; exact space.nodeFrame.align)
      (by rw [headed_x4]; omega)]
    have pe : TopHash.parent w = TopHash.parent s := by
      unfold TopHash.parent
      rw [headed_x4,TopHash.headed_mem space _ 16 (by decide)]
    rw [pe,TopHash.headed_regs s _ .x6 (by decide)]
    exact deep
  have c1 : ∀ u : MachineState, (codeBase l + 236).toNat ≤ u.pc.toNat →
      u.pc.toNat < (codeBase l + 236).toNat + 4 * ((TopHash.code.drop 59).take 17).length →
      ¬ SignerLog.Scan.TargetStages.stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c2 : ∀ u : MachineState, (appendPC l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (appendPC l).toNat + 4 * [jalWord l].length →
      ¬ SignerLog.Scan.TargetStages.stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c3 : ∀ u : MachineState, (0x3c54 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x3c54 : Word).toNat + 4 * Append.entryWords.length →
      ¬ SignerLog.Scan.TargetStages.stop l u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have r1 := slice_run (head_new l) c1 (space.head (slice_at (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)) pc)
  have r2 := slice_run (jal_site l) c2 (call_slice hp)
  have r3 := slice_run Append.entrySite c3 (Append.deeper (s := appending l w)
    (slice_at (by decide) (by decide) (by decide)) rfl v20 v4 deep')
  refine ⟨(r1.1.trans r2.1).trans r3.1,Quiet.join (Quiet.join r1.2 r2.2) r3.2,?_⟩
  rw [← stored_eq space pc]
  exact agree l _


end Alias29.U2752.LogHeads.StoreSite
