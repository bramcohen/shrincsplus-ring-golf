import VerificationStages

/-! Verification under a single hash function. Each call takes the answer
for its actual query, including when that query has already been asked.
The hash is arbitrary but fixed across all steps and stage boundaries. -/

namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)

/-- The local rules reuse ordinary steps and closed segments. A HASH
charges its entire query, even if an earlier call had the same answer. -/
inductive FixedSegment (image : Image) (h : Hash) (post : MachineState → Prop) :
    MachineState → Nat → Nat → Prop where
  | next {s} (hp : post s) : FixedSegment image h post s 0 0
  | closed {s b o} (run : Segment image (fun _ => False) s b o) :
      FixedSegment image h post s b o
  | steps {s t k c b o} (run : Steps image s k c t) (tail : FixedSegment image h post t b o) :
      FixedSegment image h post s b (c + o)
  | hash {s b o} (hf : fetch image s = some (.base .ECALL))
      (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true)
      (tail : FixedSegment image h post (writeHash s (h (hashInput s))) b o) :
      FixedSegment image h post s ((hashInput s).blocks + b) o
  | weaken {s b o B O} (run : FixedSegment image h post s b o) (hb : b ≤ B) (ho : o ≤ O) :
      FixedSegment image h post s B O

variable {image : Image} {h : Hash} {post final : MachineState → Prop} {s : MachineState}
  {b o : Nat}

/-- Existing local proofs can be used at any fixed hash. -/
theorem Segment.fixed (run : Segment image post s b o) (h : Hash) :
    FixedSegment image h post s b o := by
  induction run with
  | next hp => exact .next hp
  | miss hf => exact .closed (.miss hf)
  | fault hf hne hs => exact .closed (.fault hf hne hs)
  | stop hf hs => exact .closed (.stop hf hs)
  | steps run _ ih => exact .steps run ih
  | hash hf h0 hv _ ih => exact .hash hf h0 hv (ih _)
  | weaken _ hb ho ih => exact ih.weaken hb ho

namespace FixedSegment

theorem bind {b' o' : Nat} (run : FixedSegment image h post s b o)
    (tail : ∀ t, post t → FixedSegment image h final t b' o') :
    FixedSegment image h final s (b + b') (o + o') := by
  induction run with
  | next hp => simpa using tail _ hp
  | closed path => exact .closed (path.weaken (by omega) (by omega))
  | steps run _ ih => rw [Nat.add_assoc]; exact .steps run ih
  | hash hf h0 hv _ ih => rw [Nat.add_assoc]; exact .hash hf h0 hv ih
  | weaken _ hb ho ih => exact ih.weaken (Nat.add_le_add_right hb _) (Nat.add_le_add_right ho _)

/-- The same bounds apply if the instruction budget runs out part way
through the path. Terminal branches retain all prefix charges. -/
theorem sound (run : FixedSegment image h (fun _ => False) s b o) (fuel : Nat) :
    let r := evalWithAnswerFn h (execute image fuel s)
    r.compressions ≤ b ∧ r.residual ≤ o := by
  induction run generalizing fuel with
  | next hp => exact hp.elim
  | closed path => exact path.sound h fuel
  | steps steps tail ih =>
    clear tail
    induction steps generalizing fuel with
    | refl => simpa using ih fuel
    | step hf hs _ cont =>
      cases fuel with
      | zero => simp [execute, Execution.residual]
      | succ n =>
        have bound := cont ih n
        rw [execute_ordinary n hf hs, evalWithAnswerFn_map]
        simp only [Execution.charge, Execution.residual, Nat.zero_add] at bound ⊢
        omega
  | hash hf h0 hv _ ih =>
    cases fuel with
    | zero => simp [execute, Execution.residual]
    | succ n =>
      rw [execute_hash n hf h0 hv, evalWithAnswerFn_bind, evalWithAnswerFn_map]
      simp only [Execution.charge, Execution.residual, Nat.mul_add, Nat.add_sub_add_left]
      exact ⟨Nat.add_le_add_left (ih n).1 _, (ih n).2⟩
  | weaken _ hb ho ih => exact ⟨(ih fuel).1.trans hb, (ih fuel).2.trans ho⟩

/-- A run that has exited supplies a path at its exact charges. Thus the
fixed-hash rules impose no extra bound on inconsistent answer sequences. -/
theorem of_finished (fuel : Nat)
    (done : (evalWithAnswerFn h (execute image fuel s)).exit ≠ .unfinished) :
    let r := evalWithAnswerFn h (execute image fuel s)
    FixedSegment image h (fun _ => False) s r.compressions r.residual := by
  induction fuel generalizing s with
  | zero => simp [execute] at done
  | succ n ih =>
    cases hf : fetch image s with
    | none =>
      simp [execute, hf, Execution.residual]
      exact .closed (.miss hf)
    | some i =>
      rcases Classical.em (i = .base .ECALL) with e | e
      · subst i
        cases hv : (s.getReg .x5 = 0 && hashArgumentsValid s) with
        | false =>
          have path : FixedSegment image h (fun _ => False) s 0 1 := .closed (.stop hf hv)
          simp only [execute, hf, hv, Bool.false_eq_true, if_false]
          split <;> simpa [Execution.residual] using path
        | true =>
          obtain ⟨h0, valid⟩ := Bool.and_eq_true _ _ |>.mp hv
          have op := execute_hash n hf (of_decide_eq_true h0) valid
          rw [op, evalWithAnswerFn_bind, evalWithAnswerFn_map] at done ⊢
          simp only [Execution.charge, Execution.residual, Nat.mul_add, Nat.add_sub_add_left]
          exact .hash hf (of_decide_eq_true h0) valid (ih done)
      · cases hs : ordinaryStep s i with
        | none =>
          simp [execute_pure_ordinary_none n hf e hs, Execution.residual]
          exact .closed (.fault hf e hs)
        | some t =>
          rw [execute_ordinary n hf hs, evalWithAnswerFn_map] at done ⊢
          have paid := execute_hashCharged image h n t
          unfold HashCharged at paid
          simp only [Execution.charge, Execution.residual, Nat.zero_add,
            Nat.add_sub_assoc paid]
          exact .steps (.step hf hs (.refl t)) (ih done)

/-- For a given hash, admitting a closed path at these two allowances
is equivalent to bounding every prefix, including the completed run. -/
theorem closed_iff :
    FixedSegment image h (fun _ => False) s b o ↔
      ∀ fuel : Nat, let r := evalWithAnswerFn h (execute image fuel s)
        r.compressions ≤ b ∧ r.residual ≤ o := by
  refine ⟨fun run => run.sound, fun all => ?_⟩
  let n := o + ORACLE_QUERY_RISCV_CYCLES * b
  obtain ⟨hb, ho⟩ := all (n + 1)
  have cost := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at cost
  have done : (evalWithAnswerFn h (execute image (n + 1) s)).exit ≠ .unfinished := by
    intro live
    exact Nat.not_succ_le_self n ((execute_unfinished_steps_le _ h _ _ live).trans cost)
  exact (of_finished _ done).weaken hb ho

end FixedSegment
end ShrincsGolf.Riscv

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp

variable {s : Submission} {p : VerifyPlan} {o : Nat}

/-- The same uniform ceiling as in `verify_limits`. Both the decomposition
and the charges of its pieces may depend on the input and the fixed hash. -/
theorem fixed_verify_limits (hs : s.sizes = size)
    (paths : ∀ (h : Hash) (input : Input s.sizes .verify),
      FixedSegment (s.image .verify) h (fun _ => False) (initialState s .verify input) p.blocks o)
    (digits : p.digitSum ≤ 1660 + p.singles)
    (ordinary : verifyCycles p o ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE) :
    s.VerificationCycles (verifyCycles p o) ∧
    verifyCycles p o ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  have cycles : s.VerificationCycles (verifyCycles p o) := by
    rw [s.verificationCycles_iff_residual]
    intro h input
    obtain ⟨blocks, cost⟩ := (paths h input).sound CYCLE_LIMIT
    exact Nat.add_le_add cost (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES blocks)
  have fuel := lt_of_le_of_lt ordinary (by decide +kernel :
    size.signature * VERIFICATION_CYCLES_PER_BYTE < CYCLE_LIMIT)
  refine ⟨cycles, hs.symm ▸ ordinary, ?_, fun h input => lt_of_le_of_lt (cycles h input) fuel⟩
  intro h input
  rw [s.run_compressions, congrArg Sizes.signature hs, compression_limit_iff]
  exact ((paths h input).sound CYCLE_LIMIT).1.trans (p.fits_iff.mpr digits)

theorem fixed_candidate_limits (hs : s.sizes = size) (ho : o ≤ 256990)
    (paths : ∀ (h : Hash) (input : Input s.sizes .verify),
      FixedSegment (s.image .verify) h (fun _ => False) (initialState s .verify input)
        VerifyPlan.candidate.blocks o) :
    s.VerificationCycles (o + 293410) ∧
    o + 293410 ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  have result := fixed_verify_limits hs paths (by decide +kernel)
    ((cycle_room VerifyPlan.candidate_counts.2.2.1 o).mpr ho)
  have cost : verifyCycles VerifyPlan.candidate o = o + 293410 := by
    rw [verifyCycles, VerifyPlan.candidate_counts.2.2.1]
    rfl
  rwa [cost] at result

#print axioms Segment.fixed
#print axioms FixedSegment.bind
#print axioms FixedSegment.sound
#print axioms FixedSegment.of_finished
#print axioms FixedSegment.closed_iff
#print axioms fixed_verify_limits
#print axioms fixed_candidate_limits
end Alias29.U2752

-- rss41002
