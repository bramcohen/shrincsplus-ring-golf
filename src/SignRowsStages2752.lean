import SignRowsRun2752

/-!
Step 3 of `docs/reduction/SignerRowsCover2752.md`: the paid path as four stage programs, with the
image facts as named hypotheses.

* `Stages O Out`: the HT2, HT1, HT0 stage programs (debit, success flag, carry to the stage below)
  and the owner stage (debit, the output if it issued). `compose S p` is the paid path at `p`: the
  stages in physical order, the first failing one recorded. Image fact (I1) is the statement that
  the visit of the image at `p` is `compose S p`; it stays a hypothesis of the user.
* `compose_eval`: the run of `compose S p` against a table is `outcome`, read off the four stage
  results `r3 r2 r1 r0` (each run on the carry of the one above).
* `staged S p L x`: the stage results on the painted tapes, as a `Staged`. Under (I2) (`Local`:
  each stage, the owner included, queries only its own and upper regions and the lock) it is
  `Ordered` (`local_ordered`), so with (I3) (`Apart`) it is a `Visit4` over the blocks
  (`rows_visit`). The owner reads no `Rest` (`local_owner`).
* Lemma C is in `SignRowsReplay2752`. It replays only the success flags and the carries, never
  whole stage programs: a replayed stage reads the lower marked leaf, so its marks, machine state
  and next carry depend on the lower address.
-/
set_option autoImplicit false

namespace Uniform2752.SignRows
open ShrincsGolf OracleComp OracleSpec
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical

noncomputable section

variable {O Out : Type}

/-- The paid path as four stage programs. -/
structure Stages (O Out : Type) where
  s3 : Place → OracleComp HashSpec (ℕ × Bool × O)
  s2 : Place → O → OracleComp HashSpec (ℕ × Bool × O)
  s1 : Place → O → OracleComp HashSpec (ℕ × Bool × O)
  s0 : Place → O → OracleComp HashSpec (ℕ × Option Out)

namespace Stages
variable (S : Stages O Out)

/-- The paid path at `p`: HT2, HT1, HT0, owner; the first failing stage is the outcome. -/
def compose (p : Place) : OracleComp HashSpec (Stage ⊕ Out) :=
  S.s3 p >>= fun r3 => if r3.2.1 then
    S.s2 p r3.2.2 >>= fun r2 => if r2.2.1 then
      S.s1 p r2.2.2 >>= fun r1 => if r1.2.1 then
        S.s0 p r1.2.2 >>= fun r0 => pure (match r0.2 with
          | some o => Sum.inr o
          | none => Sum.inl Stage.owner)
      else pure (Sum.inl Stage.first)
    else pure (Sum.inl Stage.second)
  else pure (Sum.inl Stage.third)

def r3 (h : Hash) (p : Place) : ℕ × Bool × O := evalWithAnswerFn h (S.s3 p)
def r2 (h : Hash) (p : Place) : ℕ × Bool × O := evalWithAnswerFn h (S.s2 p (S.r3 h p).2.2)
def r1 (h : Hash) (p : Place) : ℕ × Bool × O := evalWithAnswerFn h (S.s1 p (S.r2 h p).2.2)
def r0 (h : Hash) (p : Place) : ℕ × Option Out := evalWithAnswerFn h (S.s0 p (S.r1 h p).2.2)

/-- The outcome read off the stage results. -/
def outcome (h : Hash) (p : Place) : Stage ⊕ Out :=
  if (S.r3 h p).2.1 then
    if (S.r2 h p).2.1 then
      if (S.r1 h p).2.1 then
        match (S.r0 h p).2 with
        | some o => Sum.inr o
        | none => Sum.inl Stage.owner
      else Sum.inl Stage.first
    else Sum.inl Stage.second
  else Sum.inl Stage.third

theorem eval_ite {α : Type} (h : Hash) (c : Prop) [Decidable c] (a b : OracleComp HashSpec α) :
    evalWithAnswerFn h (if c then a else b) =
      if c then evalWithAnswerFn h a else evalWithAnswerFn h b := by
  split_ifs <;> rfl

theorem compose_eval (h : Hash) (p : Place) :
    evalWithAnswerFn h (S.compose p) = S.outcome h p := by
  unfold compose outcome r0 r1 r2 r3
  simp only [evalWithAnswerFn_bind, eval_ite, evalWithAnswerFn_pure]

/-- A record that failed at `st` passed every stage above `st`. -/
theorem passed {h : Hash} {p : Place} {st : Stage} (e : S.outcome h p = Sum.inl st) :
    (idx st < 3 → (S.r3 h p).2.1 = true) ∧ (idx st < 2 → (S.r2 h p).2.1 = true) ∧
      (idx st < 1 → (S.r1 h p).2.1 = true) := by
  unfold outcome at e
  by_cases a3 : (S.r3 h p).2.1 = true
  · by_cases a2 : (S.r2 h p).2.1 = true
    · by_cases a1 : (S.r1 h p).2.1 = true
      · exact ⟨fun _ => a3, fun _ => a2, fun _ => a1⟩
      · rw [if_pos a3, if_pos a2, if_neg a1] at e
        cases e
        exact ⟨fun _ => a3, fun _ => a2, fun h => absurd h (by decide)⟩
    · rw [if_pos a3, if_neg a2] at e
      cases e
      exact ⟨fun _ => a3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [if_neg a3] at e
    cases e
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-! ### The painted tapes as a `Staged` -/

variable (p : Place) (L : Set Query) (x : Query → BitVec 256)

/-- The stage results at `p` on the painted tapes. -/
def staged : Staged Query (BitVec 256) (Stage ⊕ Out) where
  d3 ω := (S.r3 (paint L x ω) p).1
  ok3 ω := (S.r3 (paint L x ω) p).2.1
  d2 ω := (S.r2 (paint L x ω) p).1
  ok2 ω := (S.r2 (paint L x ω) p).2.1
  d1 ω := (S.r1 (paint L x ω) p).1
  ok1 ω := (S.r1 (paint L x ω) p).2.1
  d0 ω := (S.r0 (paint L x ω) p).1
  ok0 ω := (S.r0 (paint L x ω) p).2.isSome
  back ω := S.outcome (paint L x ω) p

/-- Image fact (I2) at `p`: each HT stage queries only its own and upper regions and the lock,
on every painted tape and every carry. -/
structure Local (R₃ R₂ R₁ R₀ : Finset Query) : Prop where
  w3 : ∀ ω, Within (↑R₃ ∪ L) (paint L x ω) (S.s3 p)
  w2 : ∀ ω o, Within (↑R₃ ∪ ↑R₂ ∪ L) (paint L x ω) (S.s2 p o)
  w1 : ∀ ω o, Within (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ L) (paint L x ω) (S.s1 p o)
  /-- the owner stage too: it reads only the four regions and the lock, never `Rest` -/
  w0 : ∀ ω o, Within (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ ∪ L) (paint L x ω) (S.s0 p o)

variable {S p L x}

theorem paint_agree {R : Set Query} {ω ω' : Query → BitVec 256} (a : ∀ q ∈ R, ω q = ω' q) :
    ∀ q ∈ R ∪ L, paint L x ω q = paint L x ω' q := by
  intro q hq
  unfold paint
  by_cases hl : q ∈ L
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl]
    rcases hq with hq | hq
    · exact a q hq
    · exact absurd hq hl

theorem agree_sub {α : Type} {S' T : Set Query} {h g : Hash} (e : ∀ q ∈ T, h q = g q)
    (st : S' ⊆ T) {oa : OracleComp HashSpec α} (w : Within S' h oa) :
    evalWithAnswerFn h oa = evalWithAnswerFn g oa :=
  (within_agree e oa (within_mono st oa w)).1

/-- **Lemma A at `p`**: under (I2) the stage results are `Ordered`. -/
theorem local_ordered {R₃ R₂ R₁ R₀ : Finset Query} (loc : S.Local p L x R₃ R₂ R₁ R₀) :
    (S.staged p L x).Ordered R₃ R₂ R₁ R₀ := by
  have e3 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ : Set Query), ω q = ω' q) →
      S.r3 (paint L x ω) p = S.r3 (paint L x ω') p := fun ω ω' a =>
    agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w3 ω)
  have e2 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ : Set Query), ω q = ω' q) →
      S.r2 (paint L x ω) p = S.r2 (paint L x ω') p := fun ω ω' a => by
    unfold r2
    rw [e3 ω ω' a]
    exact agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w2 ω _)
  have e1 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ : Set Query), ω q = ω' q) →
      S.r1 (paint L x ω) p = S.r1 (paint L x ω') p := fun ω ω' a => by
    unfold r1
    rw [e2 ω ω' a]
    exact agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w1 ω _)
  -- the narrower agreement sets, by re-running the same argument with the smaller unions
  have n3 : ∀ ω ω', (∀ q ∈ (↑R₃ : Set Query), ω q = ω' q) →
      S.r3 (paint L x ω) p = S.r3 (paint L x ω') p := fun ω ω' a =>
    agree_sub (paint_agree a) le_rfl (loc.w3 ω)
  have n2 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ : Set Query), ω q = ω' q) →
      S.r2 (paint L x ω) p = S.r2 (paint L x ω') p := fun ω ω' a => by
    unfold r2
    rw [n3 ω ω' fun q hq => a q (.inl hq)]
    exact agree_sub (paint_agree a) le_rfl (loc.w2 ω _)
  exact
    { d3 := fun ω ω' a => congrArg Prod.fst (n3 ω ω' a)
      ok3 := fun ω ω' a => congrArg (fun r => r.2.1) (n3 ω ω' a)
      d2 := fun ω ω' a => congrArg Prod.fst (n2 ω ω' a)
      ok2 := fun ω ω' a => congrArg (fun r => r.2.1) (n2 ω ω' a)
      d1 := fun ω ω' a => congrArg Prod.fst (e1 ω ω' a)
      ok1 := fun ω ω' a => congrArg (fun r => r.2.1) (e1 ω ω' a) }

/-- **The owner reads only the four regions**: under (I2), the owner's debit and outcome depend on
the redraw only through `R₃ ∪ R₂ ∪ R₁ ∪ R₀` (not through `Rest`), as `StageLaws.s0` needs. -/
theorem local_owner {R₃ R₂ R₁ R₀ : Finset Query} (loc : S.Local p L x R₃ R₂ R₁ R₀) :
    Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀) (S.staged p L x).d0 ∧
      Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀) (S.staged p L x).ok0 := by
  have e3 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ : Set Query), ω q = ω' q) →
      S.r3 (paint L x ω) p = S.r3 (paint L x ω') p := fun ω ω' a =>
    agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w3 ω)
  have e2 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ : Set Query), ω q = ω' q) →
      S.r2 (paint L x ω) p = S.r2 (paint L x ω') p := fun ω ω' a => by
    unfold r2
    rw [e3 ω ω' a]
    exact agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w2 ω _)
  have e1 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ : Set Query), ω q = ω' q) →
      S.r1 (paint L x ω) p = S.r1 (paint L x ω') p := fun ω ω' a => by
    unfold r1
    rw [e2 ω ω' a]
    exact agree_sub (paint_agree a) (fun q hq => by
      simp only [Set.mem_union] at hq ⊢; tauto) (loc.w1 ω _)
  have e0 : ∀ ω ω', (∀ q ∈ (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ : Set Query), ω q = ω' q) →
      S.r0 (paint L x ω) p = S.r0 (paint L x ω') p := fun ω ω' a => by
    unfold r0
    rw [e1 ω ω' a]
    exact agree_sub (paint_agree a) le_rfl (loc.w0 ω _)
  exact ⟨fun ω ω' a => congrArg Prod.fst (e0 ω ω' a),
    fun ω ω' a => congrArg (fun r => r.2.isSome) (e0 ω ω' a)⟩

/-- **The four rows (d) at `p`**: under (I2) and (I3) the attempt is a `Visit4` over the blocks. -/
theorem rows_visit {R₃ R₂ R₁ R₀ : Finset Query} (loc : S.Local p L x R₃ R₂ R₁ R₀)
    (ap : Staged.Apart R₃ R₂ R₁ R₀) (ω : Query → BitVec 256) :
    ((S.staged p L x).visit (R₂ := R₂) (R₁ := R₁) (R₀ := R₀)).attempt (blocks R₂ R₁ R₀ ω) =
      (S.staged p L x).attempt ω :=
  Staged.visit_attempt _ (local_ordered (R₀ := R₀) loc) ap ω

end Stages
end

#print axioms Stages.compose_eval
#print axioms Stages.passed
#print axioms Stages.local_ordered
#print axioms Stages.rows_visit
#print axioms Stages.local_owner

end Uniform2752.SignRows
