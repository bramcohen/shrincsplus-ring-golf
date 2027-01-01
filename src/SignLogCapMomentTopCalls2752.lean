import SignLogA5Actual2752
import SignLogHT3HeapReturn2752

/-! # The calls of the top call are the calls of the keygen tree (live prefix, stage E)

See docs/reduction/SignLogLivePrefix2752.md (g6r7), section "Entry, including top failure".
The proofs of `commonBuilder`, `commonSim` and `beforeTip` with the call lists kept.

* `stepsList`, `builderList`, `simList`: the three segments with their exact lists.
* `beforeTipList`: from the sign entry to the first-pass seek, the list is `calls h (leaves sk)`.
* `topCall_calls`: for every hash, the top call stops at `returnedPC` and
  `calls h (topCall sk m) = calls h (root scanFull sk)` (hit or miss).
-/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

namespace SignerLog.HT3Clear
open Alias29.Images.Tree (seed128)
open Signer.HT3Marks.Ordered (builderCalls readout)

variable {s t : MachineState} {h : Hash} {sk : SecretKey} {n c b k : Nat}

/-- Restricted steps: a prefix with no calls. -/
theorem stepsList (run : Steps restricted s n c t) :
    Prefix image h returnedPC s t n ∧ TracePrefix h returnedPC s t n [] := by
  induction run with
  | refl => exact ⟨.refl, .refl⟩
  | step op step _ ih =>
    obtain ⟨go, fetch⟩ := cutSite _ _ op
    have no : ¬ returnedPC _ := fun e => go (.inr e)
    have p := (Prefix.ordinary (h := h) no fetch step).trans ih.1
    have q := (TracePrefix.ordinary (h := h) no fetch step).trans ih.2
    simp only [List.nil_append] at q
    rw [Nat.add_comm] at p q
    exact ⟨p, q⟩

/-- The builder: its list is `calls h (leaves sk)`. -/
theorem builderList (a : LeafAll.Returned .sign h (seed128 sk) s t)
    (stay : Within h s n) (run : LeafMark.Runs .sign h s t n c b)
    (len : n = LeafAll.treeSteps .sign) :
    Prefix image h returnedPC s t n ∧ TracePrefix h returnedPC s t n (calls h (Top.leaves sk)) := by
  subst n
  have safe : SafeFetch Signer.image returnedPC h s (LeafAll.treeSteps .sign) := by
    intro j hj v i op
    have here := stay j hj
    exact ⟨fun e => here.beforeCut (.inr e), (fetch_eq here).trans op⟩
  have cut := run 0
  rw [Nat.zero_add, evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute Signer.image (LeafAll.treeSteps .sign) s) =
      { exit := .unfinished, state := t, cycles := c, compressions := b } := cut
  have both := transported safe (by rw [old]; rfl)
  rw [old] at both
  have eq : calls h (Riscv.execute Signer.image (LeafAll.treeSteps .sign) s) =
      calls h (Top.leaves sk) := readout (builderCalls a)
  rw [eq] at both
  exact ⟨both.1, both.2⟩

variable {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}

/-- `commonSim` with the list: the simulated segment issues `calls h ideal`. -/
theorem simList (run : SimRun restricted s ideal k P)
    (endpc : ∀ t a c, P t a c → returnedPC t) :
    ∃ t n c, Prefix image h returnedPC s t n ∧ TracePrefix h returnedPC s t n (calls h ideal) ∧
      returnedPC t ∧ P t (evalWithAnswerFn h ideal) c := by
  have sim := silentSim run endpc
  obtain ⟨c, post⟩ := sim.eval h
  obtain ⟨n, _, path, trace⟩ := restrictedTrace h s k
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at trace
  exact ⟨_, n, c, path, trace, endpc _ _ c post, post⟩

end SignerLog.HT3Clear

namespace LogCap.BootProof
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull leaves triples)
open Alias29.U2752.Top.Mem (sign_retrySeek sign_initial_seek sign_full)
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.HT3Walk (liveCall)
open SignerLog.HT3Clear (returnedPC dualTrace stepsList builderList simList)

/-- `beforeTip` with the list. -/
theorem beforeTipList {sk : SecretKey} {s : MachineState} (pc : s.pc = 0x5808)
    (ra : s.getReg .x1 = 0x1010) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ z i, Prefix image h returnedPC s z i ∧ TracePrefix h returnedPC s z i (calls h (leaves sk)) ∧
      sign_retrySeek (evalWithAnswerFn h (leaves sk)) z := by
  obtain ⟨v, entry, out⟩ := liveCall.call pc
  have index := (out.regs .x11 (by decide)).trans zero
  obtain ⟨t, builder, d⟩ := LeafAll.tree .sign out.pc index (out.seed key) h
  have inner := SignerLog.HT3Builder.within h out.pc index
  have leaf := builderList (sk := sk) d inner builder rfl
  have ret : t.pc = 0x5818 := by rw [d.pc, out.ra]; rfl
  have link := d.saved.1.trans (out.saved.trans ra)
  have ix := d.saved.2.trans (out.index.trans zero)
  have records : ∀ f, f < 412 → Signer.HT3Marks.Triple t f
      ((triples (evalWithAnswerFn h (leaves sk))).getD f default) := by
    intro f hf
    have lt : f < (evalWithAnswerFn h (leaves sk)).length := by
      rw [(Top.leaves_shape h sk).1]
      exact hf
    apply Signer.HT3Coeff.triple_get lt
    rw [Signer.HT3Coeff.leaf_eq h sk hf]
    exact (Signer.HT3Coeff.returned d hf).triple
  obtain ⟨z, k, c, run, _, _, seek⟩ := sign_initial_seek _ ret link ix records
  have e1 := stepsList (h := h) entry
  have e3 := stepsList (h := h) run
  have p := (e1.1.trans leaf.1).trans e3.1
  have q := (e1.2.trans leaf.2).trans e3.2
  simp only [List.nil_append, List.append_nil] at q
  exact ⟨z, _, p, q, seek⟩

/-- **The top call issues the calls of the keygen tree**, for every hash, and stops at the
return. -/
theorem topCall_calls (sk : SecretKey) (m : Message) (h : Hash) :
    returnedPC (evalWithAnswerFn h (topCall sk m)).1 ∧
      calls h (topCall sk m) = calls h (root scanFull sk) := by
  have inputs : (readBuffer (initialState sub .sign (sk, m)) 0 32,
      readBuffer (initialState sub .sign (sk, m)) 48 32) = (sk, m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk, m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨z, i, pre, tr, seek⟩ := beforeTipList (s := treeState (tailEntry sk m)) rfl rfl rfl key h
  obtain ⟨t, n, c, p2, tr2, pc, _⟩ := simList (h := h) (sign_full seek) (fun _ _ _ post => post.1)
  have path := pre.trans p2
  have trace := tr.trans tr2
  have lists : calls h (leaves sk) ++ calls h (Top.fullPass (triples (evalWithAnswerFn h (leaves sk)))) =
      calls h (root scanFull sk) := (Top.Mem.SignerHeap.calls_root h sk).symm
  rw [lists] at trace
  obtain ⟨_, v, k', _, back, cap, priced, _⟩ := pricedReturn sk m h
  have ref := (dualTrace priced).2.1
  have a := path.finish (.inl pc) (show i + n ≤ (i + n) + k' by omega)
  have b := ref.finish (.inl back.2.1) (show k' ≤ (i + n) + k' by omega)
  have len : i + n = k' := congrArg Prod.snd (a.symm.trans b)
  have room : i + n ≤ CYCLE_LIMIT := len.le.trans (cap.trans (by decide +kernel))
  have state : (evalWithAnswerFn h (topCall sk m)).1 = t :=
    congrArg Prod.fst (path.finish (.inl pc) room)
  refine ⟨?_, ?_⟩
  · rw [state]; exact pc
  · exact trace.finish (.refl _) pc room

#print axioms SignerLog.HT3Clear.stepsList
#print axioms SignerLog.HT3Clear.builderList
#print axioms SignerLog.HT3Clear.simList
#print axioms beforeTipList
#print axioms topCall_calls

end LogCap.BootProof
end Alias29.U2752
