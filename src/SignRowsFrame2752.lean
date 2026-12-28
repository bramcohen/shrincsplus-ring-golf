import SignRowsReplay2752

/-!
The four rows on the actual frame: `SignRowsStages2752`'s `staged` / `rows_visit` restated on the
frame's redraw `D → W` (the referee's Query-versus-`D` point).

* `stagedD S p T`: the stage results at `p` on the tapes `T ω`, `ω : D → W`.
* `TapeAgree T L M`: redraws that agree on `A ⊆ D` give tapes that agree on every query of `A ∪ L`
  outside `M`.
* `LocalD`: (I2) on `D`. Each stage, the owner included, queries only its own and upper regions and
  the lock, and none of those queries is in `M`.
* `localD_ordered`, `localD_owner`, `rowsD_visit`: the `Ordered` shape, the owner reading only the
  four regions, and the `Visit4` over the blocks of `D`.
* `frame_agree`: the comparison frame's tape `frameTape s n L x a` satisfies `TapeAgree` with
  `M = range (message s)`.
-/
set_option autoImplicit false

namespace Uniform2752.GiveUp
namespace Phys
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.SignRows (Within within_agree within_mono Stages Staged Reads blocks)
open scoped Classical
noncomputable section
attribute [local irreducible] footprint seed message index stream

variable {D : Finset Query} {O Out : Type}

/-- Agreement of the redraws on `A` gives agreement of the tapes on `A ∪ L`, off `M`. -/
def TapeAgree (T : (D → BitVec 256) → Hash) (L : Set D) (M : Set Query) : Prop :=
  ∀ (A : Set D) (ω ω' : D → BitVec 256), (∀ d ∈ A, ω d = ω' d) →
    ∀ q ∈ liftD (A ∪ L), q ∉ M → T ω q = T ω' q

section
variable (S : Stages O Out) (p : Digest.Place) (T : (D → BitVec 256) → Hash)

/-- The stage results at `p` on the tapes `T ω`. -/
def stagedD : Staged D (BitVec 256) (Stage ⊕ Out) where
  d3 ω := (S.r3 (T ω) p).1
  ok3 ω := (S.r3 (T ω) p).2.1
  d2 ω := (S.r2 (T ω) p).1
  ok2 ω := (S.r2 (T ω) p).2.1
  d1 ω := (S.r1 (T ω) p).1
  ok1 ω := (S.r1 (T ω) p).2.1
  d0 ω := (S.r0 (T ω) p).1
  ok0 ω := (S.r0 (T ω) p).2.isSome
  back ω := S.outcome (T ω) p

/-- (I2) on `D`, with the queried cells outside `M`. -/
structure LocalD (L : Set D) (M : Set Query) (R₃ R₂ R₁ R₀ : Finset D) : Prop where
  w3 : ∀ ω, Within (liftD (↑R₃ ∪ L)) (T ω) (S.s3 p)
  w2 : ∀ ω o, Within (liftD (↑R₃ ∪ ↑R₂ ∪ L)) (T ω) (S.s2 p o)
  w1 : ∀ ω o, Within (liftD (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ L)) (T ω) (S.s1 p o)
  w0 : ∀ ω o, Within (liftD (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ ∪ L)) (T ω) (S.s0 p o)
  avoid : ∀ q ∈ liftD (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ ∪ L), q ∉ M
end

variable {S : Stages O Out} {p : Digest.Place} {T : (D → BitVec 256) → Hash} {L : Set D}
  {M : Set Query} {R₃ R₂ R₁ R₀ : Finset D}

/-- Tapes agree on a localized set: the agreement set plus the lock, off `M`. -/
private theorem run_eq {α : Type} (ta : TapeAgree T L M) {A B : Set D}
    (sub : B ⊆ A) (avoid : ∀ q ∈ liftD (B ∪ L), q ∉ M) {ω ω' : D → BitVec 256}
    (agree : ∀ d ∈ A, ω d = ω' d) {oa : OracleComp HashSpec α}
    (w : Within (liftD (B ∪ L)) (T ω) oa) :
    evalWithAnswerFn (T ω) oa = evalWithAnswerFn (T ω') oa :=
  (within_agree (fun q hq => ta B ω ω' (fun d hd => agree d (sub hd)) q hq (avoid q hq)) oa w).1

private theorem av (loc : LocalD S p T L M R₃ R₂ R₁ R₀) {B : Set D}
    (sub : B ⊆ ↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀) : ∀ q ∈ liftD (B ∪ L), q ∉ M :=
  fun q hq => loc.avoid q (liftD_mono (Set.union_subset_union_left L sub) hq)

private theorem s3 {A : Set D} (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀)
    (sub : (↑R₃ : Set D) ⊆ A) {ω ω' : D → BitVec 256} (agree : ∀ d ∈ A, ω d = ω' d) :
    S.r3 (T ω) p = S.r3 (T ω') p :=
  run_eq ta sub (av loc (fun _ hd => .inl (.inl (.inl hd)))) agree (loc.w3 ω)

private theorem s2 {A : Set D} (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀)
    (sub : (↑R₃ ∪ ↑R₂ : Set D) ⊆ A) {ω ω' : D → BitVec 256} (agree : ∀ d ∈ A, ω d = ω' d) :
    S.r2 (T ω) p = S.r2 (T ω') p := by
  unfold Stages.r2
  rw [s3 ta loc (fun d hd => sub (.inl hd)) agree]
  exact run_eq ta sub (av loc (fun d hd => by
    rcases hd with hd | hd
    · exact .inl (.inl (.inl hd))
    · exact .inl (.inl (.inr hd)))) agree (loc.w2 ω _)

private theorem s1 {A : Set D} (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀)
    (sub : (↑R₃ ∪ ↑R₂ ∪ ↑R₁ : Set D) ⊆ A) {ω ω' : D → BitVec 256} (agree : ∀ d ∈ A, ω d = ω' d) :
    S.r1 (T ω) p = S.r1 (T ω') p := by
  unfold Stages.r1
  rw [s2 ta loc (fun d hd => sub (.inl hd)) agree]
  exact run_eq ta sub (av loc (fun d hd => .inl hd)) agree (loc.w1 ω _)

private theorem s0 {A : Set D} (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀)
    (sub : (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀ : Set D) ⊆ A) {ω ω' : D → BitVec 256}
    (agree : ∀ d ∈ A, ω d = ω' d) :
    S.r0 (T ω) p = S.r0 (T ω') p := by
  unfold Stages.r0
  rw [s1 ta loc (fun d hd => sub (.inl hd)) agree]
  exact run_eq ta sub (av loc le_rfl) agree (loc.w0 ω _)

/-- **Lemma A on the frame's redraw.** -/
theorem localD_ordered (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀) :
    (stagedD S p T).Ordered R₃ R₂ R₁ R₀ :=
  { d3 := fun _ _ a => congrArg Prod.fst (s3 ta loc le_rfl a)
    ok3 := fun _ _ a => congrArg (fun r => r.2.1) (s3 ta loc le_rfl a)
    d2 := fun _ _ a => congrArg Prod.fst (s2 ta loc le_rfl a)
    ok2 := fun _ _ a => congrArg (fun r => r.2.1) (s2 ta loc le_rfl a)
    d1 := fun _ _ a => congrArg Prod.fst (s1 ta loc le_rfl a)
    ok1 := fun _ _ a => congrArg (fun r => r.2.1) (s1 ta loc le_rfl a) }

/-- The owner sees the redraw only through the four regions. -/
theorem localD_owner (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀) :
    Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀) (stagedD S p T).d0 ∧
      Reads (↑R₃ ∪ ↑R₂ ∪ ↑R₁ ∪ ↑R₀) (stagedD S p T).ok0 :=
  ⟨fun _ _ a => congrArg Prod.fst (s0 ta loc le_rfl a),
    fun _ _ a => congrArg (fun r => r.2.isSome) (s0 ta loc le_rfl a)⟩

/-- **The four rows (d) on the frame's redraw.** -/
theorem rowsD_visit (ta : TapeAgree T L M) (loc : LocalD S p T L M R₃ R₂ R₁ R₀)
    (ap : Staged.Apart R₃ R₂ R₁ R₀) (ω : D → BitVec 256) :
    ((stagedD S p T).visit (R₂ := R₂) (R₁ := R₁) (R₀ := R₀)).attempt (blocks R₂ R₁ R₀ ω) =
      (stagedD S p T).attempt ω :=
  Staged.visit_attempt _ (localD_ordered ta loc) ap ω

/-- **The comparison frame's tape** agrees off the message family. -/
theorem frame_agree (s : MachineState) (n : ℕ) (L : Set D) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) : TapeAgree (frameTape s n L x a) L (Set.range (message s)) := by
  intro A ω ω' agree q ⟨hq, hl⟩ hm
  have len : (2^25 : ℕ) ≤ 2^64 := by decide
  unfold frameTape
  rw [(Refresh.prefix_visible len s n _).outside q hm, (Refresh.prefix_visible len s n _).outside q hm]
  simp only [extend, Refresh.refresh, Refresh.paint, dif_pos hq]
  by_cases lk : (⟨q, hq⟩ : D) ∈ L
  · rw [if_pos lk, if_pos lk]
  · rw [if_neg lk, if_neg lk]
    rcases hl with ha | hl
    · rw [agree _ ha]
    · exact absurd hl lk

#print axioms localD_ordered
#print axioms localD_owner
#print axioms rowsD_visit
#print axioms frame_agree

end
end Phys
end Uniform2752.GiveUp
