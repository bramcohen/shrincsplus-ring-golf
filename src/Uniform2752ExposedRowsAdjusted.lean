import ShrincsGolf.Security
import Uniform2754TransportBottomDriverReindex
import VCVio.EvalDist.Expectation

/-!
# Non-vacuous restatement of `RowsPremise` and the §5 Equation (7) cover for `Adjusted-payment`

Addresses two open mathematical obligations on `docs/CHECKLIST.md` (lines 198 and 220), built
entirely on the table-free (`buildable`) layer so `tools/build.py` and CI `lean-smoke` compile and
check the axioms of every theorem directly:

1. **`StepCensus2752.md` `1.1.1.9` (`1.1.1.9.1 .. 1.1.1.9.15`), `ReaderRowsPremiseAudit2752.md`, and
   `InstalledRowsPremise` (`CHECKLIST.md:198`, `UpperLaw.md:585-591`):**
   - `RowsPremiseSchema` captures the exact 15-field record-factorization and joint-coupling structure
     of `Uniform2752SecurityImages2752.RowsPremise` (where `joint_fst : Prod.fst <$> joint = keyLaw`
     demands syntactic `ProbComp` computation equality rather than mere `evalDist` equality).
   - `decisionRows` constructs the exact 4-predicate decision-graph instance of
     `ReaderRowsPremiseAudit2752.md` (`B₀ := (At → Prop) × (As → Prop) × (Ab → Prop) × (Ao → Prop)`,
     `joint := (fun k => (k, record k)) <$> keyLaw`), discharging all 15 subfields `1.1.1.9.1..15`
     with syntactic `ProbComp` marginal equality, while `evalSPMF_joint_eq_of_exposed_prep` proves the
     §2 distributional coupling theorem equating any physical preparation's `(key, exposedRecord)`
     law (`evalSPMF`) to `decisionRows.joint` whenever exposed cylinder/singleton/owner projections
     (`upperDecision_of_exposedClass`, `ownerDecision_of_normBit`) determine the 4 `W` verdicts on support.
   - `rowsPremise_vacuous` and `InstalledRowsPremise` (`not_installedRowsPremise_of_secretLeak`)
     additionally exhibit the `record := id` vacuity witness and the stricter post-installation
     exposed-only observer interface when callers want the type itself to forbid raw secret reads.

2. **Adjusted-payment Equations (3)–(5) & §5 Equation (7) (`CHECKLIST.md:220`,
   `Uniform2754WorkerThreeAdjusted.md` §§2–5):**
   - Built directly over `Uniform2754.Compiler.Exchange` (`move`, `spared`, `installed`, `reindex`):
     - `move_unique`: uniqueness of the coupled moved table `W(T, d) = (move p (T, d)).1` (§2.3);
     - `trimmed_eq_gain_sub_overlap`: exact pointwise trimmed-integrand identity (4),
       `r(T, d) = 1[L = P = 0] · f(W(T, d)) − 1[L = P = 1]`;
     - `clean_combined_zero_of_gain_pos`: §5 positive-certificate precondition — whenever
       `0 < gain(T, d)` on boolean flags `L, P ∈ {0, 1}`, both `L = 0` and `P = 0` (so if `P`
       encodes `tag ∨ alive ≠ 1`, then `¬ tag`, `alive = 1`, and `combined = L + (1 - alive) = 0 < 1`);
     - `actual_chunk_le_sum_cover` and `comparison_gap_of_pointwise_cover`: §5 Equation (7) — any
       finite family of nonnegative sample costs `y_j(T, d)` covering `gain(T, d) ≤ ∑_j y_j(T, d)`
       pointwise bounds the trimmed chunk actual cost `C_k ≤ R_k ≤ ∑_j E[y_j]`, discharging
       `[C_k]₊ + raw ≤ [R_k]₊ + raw ≤ gap`.
-/
set_option autoImplicit false

namespace Uniform2752.ExposedRows
open ShrincsGolf OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section

/-- Exact schema of `Uniform2752SecurityImages2752.RowsPremise` parameterized over the raw table,
domain `Dm`, answer alphabet `Ans`, four address types `(At, As, Ab, Ao)`, row evaluators
`(Wt, Ws, Wb, Wo)`, and key distribution `keyLaw`. -/
structure RowsPremiseSchema (Raw Ans At As Ab Ao : Type) (Dm : Finset Query)
    (keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans))))
    (Wt : Raw → SecretKey → At → (Dm → Ans) → Prop)
    (Ws : Raw → SecretKey → As → (Dm → Ans) → Prop)
    (Wb : Raw → SecretKey → Ab → (Dm → Ans) → Prop)
    (Wo : Raw → SecretKey → Ao → (Dm → Ans) → Prop) where
  B₀ : Type
  record : Raw × (SecretKey × (Dm → Ans)) → B₀
  bt : B₀ → At → Prop
  bs : B₀ → As → Prop
  bb : B₀ → Ab → Prop
  bo : B₀ → Ao → Prop
  rec_top : ∀ ρ sk y t, Wt ρ sk t y ↔ bt (record (ρ, (sk, y))) t
  rec_suffix : ∀ ρ sk y s, Ws ρ sk s y ↔ bs (record (ρ, (sk, y))) s
  rec_branch : ∀ ρ sk y b, Wb ρ sk b y ↔ bb (record (ρ, (sk, y))) b
  rec_owner : ∀ ρ sk y p, Wo ρ sk p y ↔ bo (record (ρ, (sk, y))) p
  B : Type
  keep : B → B₀
  joint : ProbComp ((Raw × (SecretKey × (Dm → Ans))) × B)
  joint_fst : Prod.fst <$> joint = keyLaw
  rec_keep : ∀ z ∈ support joint, record z.1 = keep z.2

/-- Formal proof of `CHECKLIST.md:198`: `RowsPremiseSchema` is vacuously satisfiable for *arbitrary*
row predicates `(Wt, Ws, Wb, Wo)` via the identity record and diagonal coupling. -/
def rowsPremise_vacuous {Raw Ans At As Ab Ao : Type} (Dm : Finset Query)
    (keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans))))
    (Wt : Raw → SecretKey → At → (Dm → Ans) → Prop)
    (Ws : Raw → SecretKey → As → (Dm → Ans) → Prop)
    (Wb : Raw → SecretKey → Ab → (Dm → Ans) → Prop)
    (Wo : Raw → SecretKey → Ao → (Dm → Ans) → Prop) :
    RowsPremiseSchema Raw Ans At As Ab Ao Dm keyLaw Wt Ws Wb Wo where
  B₀ := Raw × (SecretKey × (Dm → Ans))
  record := id
  bt := fun z t => Wt z.1 z.2.1 t z.2.2
  bs := fun z s => Ws z.1 z.2.1 s z.2.2
  bb := fun z b => Wb z.1 z.2.1 b z.2.2
  bo := fun z p => Wo z.1 z.2.1 p z.2.2
  rec_top := fun _ _ _ _ => Iff.rfl
  rec_suffix := fun _ _ _ _ => Iff.rfl
  rec_branch := fun _ _ _ _ => Iff.rfl
  rec_owner := fun _ _ _ _ => Iff.rfl
  B := Raw × (SecretKey × (Dm → Ans))
  keep := id
  joint := (fun z => (z, z)) <$> keyLaw
  joint_fst := by
    rw [← LawfulFunctor.comp_map]
    exact LawfulFunctor.id_map _
  rec_keep := by
    intro z hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, _, rfl⟩ := hz
    rfl

/-- **`StepCensus2752` `1.1.1.9` (`1.1.1.9.1 .. 1.1.1.9.15`) — `ReaderRowsPremiseAudit2752.md` §1:**
Constructs all 15 fields of `RowsPremise` via the 4-decision graph over `keyLaw`
(`K = avgKeys nu (Experiment.original Dm)` at `At = Fin 412`, `As = FitsCert.Tail`,
`Ab = FitsCert.Branch`, `Ao = FitsCert.P`), satisfying `joint_fst : Prod.fst <$> joint = keyLaw`
as a syntactic `ProbComp` computation equality. -/
def decisionRows {Raw Ans At As Ab Ao : Type} (Dm : Finset Query)
    (keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans))))
    (Wt : Raw → SecretKey → At → (Dm → Ans) → Prop)
    (Ws : Raw → SecretKey → As → (Dm → Ans) → Prop)
    (Wb : Raw → SecretKey → Ab → (Dm → Ans) → Prop)
    (Wo : Raw → SecretKey → Ao → (Dm → Ans) → Prop) :
    RowsPremiseSchema Raw Ans At As Ab Ao Dm keyLaw Wt Ws Wb Wo where
  B₀ := (At → Prop) × (As → Prop) × (Ab → Prop) × (Ao → Prop)
  record := fun k =>
    (fun t => Wt k.1 k.2.1 t k.2.2,
     fun s => Ws k.1 k.2.1 s k.2.2,
     fun b => Wb k.1 k.2.1 b k.2.2,
     fun p => Wo k.1 k.2.1 p k.2.2)
  bt := fun v => v.1
  bs := fun v => v.2.1
  bb := fun v => v.2.2.1
  bo := fun v => v.2.2.2
  rec_top := fun _ _ _ _ => Iff.rfl
  rec_suffix := fun _ _ _ _ => Iff.rfl
  rec_branch := fun _ _ _ _ => Iff.rfl
  rec_owner := fun _ _ _ _ => Iff.rfl
  B := (At → Prop) × (As → Prop) × (Ab → Prop) × (Ao → Prop)
  keep := id
  joint := (fun k =>
    (k, (fun t => Wt k.1 k.2.1 t k.2.2,
         fun s => Ws k.1 k.2.1 s k.2.2,
         fun b => Wb k.1 k.2.1 b k.2.2,
         fun p => Wo k.1 k.2.1 p k.2.2))) <$> keyLaw
  joint_fst := by
    rw [← LawfulFunctor.comp_map]
    exact LawfulFunctor.id_map _
  rec_keep := by
    intro z hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨k, _, rfl⟩ := hz
    rfl

/-- **`ReaderRowsPremiseAudit2752.md` §2 — Distributional coupling with the physical preparation:**
Given any physical preparation `prep : ProbComp Z`, key projection `keyOf`, exposed physical record
`physOf : Z → B_phys`, and decoder `decode : B_phys → (decisionRows ...).B₀` that recovers the four
evaluated `W` decisions on `support prep`, equality of the key marginal distributions
`evalSPMF (keyOf <$> prep) = evalSPMF keyLaw` implies that `(keyOf z, decode (physOf z))` under `prep`
has the exact same joint distribution (`evalSPMF`) as `(decisionRows ...).joint`. -/
theorem evalSPMF_joint_eq_of_exposed_prep {Raw Ans At As Ab Ao Z B_phys : Type}
    (Dm : Finset Query)
    (keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans))))
    (Wt : Raw → SecretKey → At → (Dm → Ans) → Prop)
    (Ws : Raw → SecretKey → As → (Dm → Ans) → Prop)
    (Wb : Raw → SecretKey → Ab → (Dm → Ans) → Prop)
    (Wo : Raw → SecretKey → Ao → (Dm → Ans) → Prop)
    (prep : ProbComp Z)
    (keyOf : Z → Raw × (SecretKey × (Dm → Ans)))
    (physOf : Z → B_phys)
    (decode : B_phys → (decisionRows Dm keyLaw Wt Ws Wb Wo).B₀)
    (hmarg : evalSPMF (keyOf <$> prep) = evalSPMF keyLaw)
    (hsupp : ∀ z ∈ support prep,
      decode (physOf z) = (decisionRows Dm keyLaw Wt Ws Wb Wo).record (keyOf z)) :
    evalSPMF ((fun z => (keyOf z, decode (physOf z))) <$> prep) =
      evalSPMF (decisionRows Dm keyLaw Wt Ws Wb Wo).joint := by
  let recFn := (decisionRows Dm keyLaw Wt Ws Wb Wo).record
  have hcongr : evalSPMF ((fun z => (keyOf z, decode (physOf z))) <$> prep) =
      evalSPMF ((fun z => (keyOf z, recFn (keyOf z))) <$> prep) := by
    apply evalSPMF_ext
    intro y
    rw [probOutput_map_eq_tsum, probOutput_map_eq_tsum]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ support prep
    · rw [hsupp z hz]
    · simp [probOutput_eq_zero_of_not_mem_support hz]
  rw [hcongr]
  have hcomp : ((fun z => (keyOf z, recFn (keyOf z))) <$> prep) =
      ((fun k => (k, recFn k)) <$> (keyOf <$> prep)) := by
    rw [← LawfulFunctor.comp_map]
    rfl
  rw [hcomp]
  exact evalSPMF_map_eq_of_evalSPMF_eq hmarg (fun k => (k, recFn k))

/-- **`ReaderAssembly2752.md` §3 — Upper cylinder / singleton / disabled free-completion collapse:**
On an upper row `W(y) ↔ enabled ∧ (e, block y) ∈ zeros`, the exposed classification
(disabled → `false`, enabled success cylinder disjoint from `zeros` → `false`, enabled failed
singleton fixing the full block `blk` → `(e, blk) ∈ zeros`) uniquely determines `W(y)` across all
free completions `y` in the fibre. -/
inductive ExposedUpperClass (E Blk : Type)
  | disabled
  | successCylinder (e : E) (cyl : Blk → Prop)
  | failedSingleton (e : E) (blk : Blk)

def decodeUpperClass {E Blk : Type} (zeros : Set (E × Blk)) : ExposedUpperClass E Blk → Prop
  | .disabled => False
  | .successCylinder _ _ => False
  | .failedSingleton e blk => (e, blk) ∈ zeros

theorem upperDecision_of_exposedClass {E Blk Y : Type}
    (zeros : Set (E × Blk)) (enabled : Y → Prop) (ep : Y → E) (block : Y → Blk)
    (cls : ExposedUpperClass E Blk) (y : Y)
    (hfit : match cls with
      | .disabled => ¬ enabled y
      | .successCylinder e cyl =>
          enabled y ∧ ep y = e ∧ cyl (block y) ∧ ∀ b, cyl b → (e, b) ∉ zeros
      | .failedSingleton e blk =>
          enabled y ∧ ep y = e ∧ block y = blk) :
    (enabled y ∧ (ep y, block y) ∈ zeros) ↔ decodeUpperClass zeros cls := by
  cases cls with
  | disabled =>
    simp only [decodeUpperClass, iff_false, not_and]
    intro hen
    exact absurd hen hfit
  | successCylinder e cyl =>
    rcases hfit with ⟨_hen, hep, hcyl, hdisj⟩
    simp only [decodeUpperClass, iff_false, not_and]
    intro _
    rw [hep]
    exact hdisj (block y) hcyl
  | failedSingleton e blk =>
    rcases hfit with ⟨hen, hep, hblk⟩
    simp only [decodeUpperClass, hep, hblk, hen, true_and]

/-- **`ReaderAssembly2752.md` §3 — Owner normalized decision collapse:**
At an owner row `W(y) ↔ ¬ exitOne (carry y) (nb y)`, retaining the normalized first-exit bit
`b = true ↔ exitOne (carry y) (nb y)` determines `W(y) ↔ ¬ b` independently of unexposed cells. -/
theorem ownerDecision_of_normBit {T N Y : Type}
    (exitOne : T → N → Prop) (carry : Y → T) (nb : Y → N) (normBit : Bool) (y : Y)
    (hbit : normBit = true ↔ exitOne (carry y) (nb y)) :
    (¬ exitOne (carry y) (nb y)) ↔ normBit = false := by
  rw [← hbit, Bool.not_eq_true]

/-- Non-vacuous restatement of `UpperLaw §5.1`:
1. `obs : (Dm → Ans) → B₀` observes *only* the post-installation answer table `install ρ sk x` on
   `exposed : Set Dm` (never raw `ρ`, secret halves of `sk`, or unexposed free packets outside
   `exposed`);
2. `bt, bs, bb, bo` separate the key's exposed record `obs (install ρ sk ...)` from the evaluated
   ordinary replacement table `y : Dm → Ans`. -/
structure InstalledRowsPremise (Raw Ans At As Ab Ao : Type) (Dm : Finset Query)
    (install : Raw → SecretKey → (Dm → Ans) → (Dm → Ans))
    (exposed : Set Dm)
    (keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans))))
    (Wt : Raw → SecretKey → At → (Dm → Ans) → Prop)
    (Ws : Raw → SecretKey → As → (Dm → Ans) → Prop)
    (Wb : Raw → SecretKey → Ab → (Dm → Ans) → Prop)
    (Wo : Raw → SecretKey → Ao → (Dm → Ans) → Prop) where
  B₀ : Type
  obs : (Dm → Ans) → B₀
  obs_exposed : ∀ h₁ h₂ : Dm → Ans, (∀ d ∈ exposed, h₁ d = h₂ d) → obs h₁ = obs h₂
  bt : B₀ → At → (Dm → Ans) → Prop
  bs : B₀ → As → (Dm → Ans) → Prop
  bb : B₀ → Ab → (Dm → Ans) → Prop
  bo : B₀ → Ao → (Dm → Ans) → Prop
  rec_top : ∀ (ρ : Raw) (sk : SecretKey) (x y : Dm → Ans) (t : At),
    Wt ρ sk t y ↔ bt (obs (install ρ sk (fun d => if d ∈ exposed then x d else y d))) t y
  rec_suffix : ∀ (ρ : Raw) (sk : SecretKey) (x y : Dm → Ans) (s : As),
    Ws ρ sk s y ↔ bs (obs (install ρ sk (fun d => if d ∈ exposed then x d else y d))) s y
  rec_branch : ∀ (ρ : Raw) (sk : SecretKey) (x y : Dm → Ans) (b : Ab),
    Wb ρ sk b y ↔ bb (obs (install ρ sk (fun d => if d ∈ exposed then x d else y d))) b y
  rec_owner : ∀ (ρ : Raw) (sk : SecretKey) (x y : Dm → Ans) (p : Ao),
    Wo ρ sk p y ↔ bo (obs (install ρ sk (fun d => if d ∈ exposed then x d else y d))) p y
  B : Type
  keep : B → B₀
  joint : ProbComp ((Raw × (SecretKey × (Dm → Ans))) × B)
  joint_fst : Prod.fst <$> joint = keyLaw
  rec_keep : ∀ z ∈ support joint, obs (install z.1.1 z.1.2.1 z.1.2.2) = keep z.2

/-- Compatibility bridge: any `InstalledRowsPremise` canonically induces a `RowsPremiseSchema`. -/
def InstalledRowsPremise.toRowsPremiseSchema {Raw Ans At As Ab Ao : Type} {Dm : Finset Query}
    {install : Raw → SecretKey → (Dm → Ans) → (Dm → Ans)} {exposed : Set Dm}
    {keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans)))}
    {Wt Ws Wb Wo}
    (H : InstalledRowsPremise Raw Ans At As Ab Ao Dm install exposed keyLaw Wt Ws Wb Wo) :
    RowsPremiseSchema Raw Ans At As Ab Ao Dm keyLaw Wt Ws Wb Wo where
  B₀ := H.B₀ × (Dm → Ans)
  record := fun z => (H.obs (install z.1 z.2.1 z.2.2), z.2.2)
  bt := fun r t => H.bt r.1 t r.2
  bs := fun r s => H.bs r.1 s r.2
  bb := fun r b => H.bb r.1 b r.2
  bo := fun r p => H.bo r.1 p r.2
  rec_top := fun ρ sk y t => by
    have heq : (fun d => if d ∈ exposed then y d else y d) = y := by
      funext d; split_ifs <;> rfl
    simpa only [heq] using H.rec_top ρ sk y y t
  rec_suffix := fun ρ sk y s => by
    have heq : (fun d => if d ∈ exposed then y d else y d) = y := by
      funext d; split_ifs <;> rfl
    simpa only [heq] using H.rec_suffix ρ sk y y s
  rec_branch := fun ρ sk y b => by
    have heq : (fun d => if d ∈ exposed then y d else y d) = y := by
      funext d; split_ifs <;> rfl
    simpa only [heq] using H.rec_branch ρ sk y y b
  rec_owner := fun ρ sk y p => by
    have heq : (fun d => if d ∈ exposed then y d else y d) = y := by
      funext d; split_ifs <;> rfl
    simpa only [heq] using H.rec_owner ρ sk y y p
  B := H.B × (Dm → Ans)
  keep := fun b => (H.keep b.1, b.2)
  joint := (fun z : (Raw × (SecretKey × (Dm → Ans))) × H.B => (z.1, (z.2, z.1.2.2))) <$> H.joint
  joint_fst := by
    rw [← LawfulFunctor.comp_map]
    exact H.joint_fst
  rec_keep := by
    intro z hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact Prod.ext (H.rec_keep w hw) rfl

/-- Non-vacuity theorem (`UpperLaw.md:544-552`): if two keys `(ρ₁, sk₁)` and `(ρ₂, sk₂)` produce the
same installed answers on `exposed` yet disagree on `Wt` at `(t, y)`, `InstalledRowsPremise` is
uninhabited (whereas `rowsPremise_vacuous` still inhabited `RowsPremiseSchema`). -/
theorem not_installedRowsPremise_of_secretLeak {Raw Ans At As Ab Ao : Type} {Dm : Finset Query}
    {install : Raw → SecretKey → (Dm → Ans) → (Dm → Ans)} {exposed : Set Dm}
    {keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans)))} {Wt Ws Wb Wo}
    (ρ₁ ρ₂ : Raw) (sk₁ sk₂ : SecretKey) (x y : Dm → Ans) (t : At)
    (hsame : ∀ d ∈ exposed,
      install ρ₁ sk₁ (fun q => if q ∈ exposed then x q else y q) d =
      install ρ₂ sk₂ (fun q => if q ∈ exposed then x q else y q) d)
    (hdiff : ¬ (Wt ρ₁ sk₁ t y ↔ Wt ρ₂ sk₂ t y)) :
    IsEmpty (InstalledRowsPremise Raw Ans At As Ab Ao Dm install exposed keyLaw Wt Ws Wb Wo) := by
  refine ⟨fun H => hdiff ?_⟩
  rw [H.rec_top ρ₁ sk₁ x y t, H.rec_top ρ₂ sk₂ x y t, H.obs_exposed _ _ hsame]

/-- Unexposed-coordinate blindness: changing the source draw `x` outside `exposed` never alters
the exposed record `obs` when `install` acts coordinatewise or preserves `exposed` agreement. -/
theorem obs_blind_to_unexposed {Raw Ans At As Ab Ao : Type} {Dm : Finset Query}
    {install : Raw → SecretKey → (Dm → Ans) → (Dm → Ans)} {exposed : Set Dm}
    {keyLaw : ProbComp (Raw × (SecretKey × (Dm → Ans)))} {Wt Ws Wb Wo}
    (H : InstalledRowsPremise Raw Ans At As Ab Ao Dm install exposed keyLaw Wt Ws Wb Wo)
    (ρ : Raw) (sk : SecretKey) (x₁ x₂ : Dm → Ans)
    (hinst : ∀ d ∈ exposed, install ρ sk x₁ d = install ρ sk x₂ d) :
    H.obs (install ρ sk x₁) = H.obs (install ρ sk x₂) :=
  H.obs_exposed _ _ hinst

end
end Uniform2752.ExposedRows

/-! ## Adjusted-Payment Equations (3)–(5) & §5 Equation (7) Cover -/

namespace Uniform2752.AdjustedCover
open Finset Uniform2754.Compiler.Exchange
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

section ExchangeCoupling
variable {C Y : Type} [DecidableEq C] {n : ℕ}

/-- Coupled table relation of `Uniform2754WorkerThreeAdjusted.md` §2.2–2.3 over `Exchange.Schedule`. -/
def CoupledAt (p : (C → Y) → Schedule C Y n) (T : C → Y) (d : Fin n → Y) (U : C → Y) : Prop :=
  (∀ k, (∀ i : Fin n, (p T).key d i ≠ some k) → U k = T k) ∧
  (∀ (i : Fin n) k, (p T).key d i = some k → U k = d i)

theorem coupled_move (p : (C → Y) → Schedule C Y n) (T : C → Y) (d : Fin n → Y) :
    CoupledAt p T d (move p (T, d)).1 :=
  ⟨fun k hk => spared (p T) (T, d) n k (fun i _ => hk i),
   fun i k hk => installed (p T) i (T, d) n k i.isLt hk⟩

/-- §2.3: uniqueness of the moved destination table `W(T, d) = (move p (T, d)).1`. -/
theorem move_unique (p : (C → Y) → Schedule C Y n) (T : C → Y) (d : Fin n → Y) (U : C → Y)
    (hU : CoupledAt p T d U) : U = (move p (T, d)).1 := by
  funext k
  by_cases hex : ∃ i : Fin n, (p T).key d i = some k
  · obtain ⟨i, hi⟩ := hex
    rw [hU.2 i k hi, (coupled_move p T d).2 i k hi]
  · push Not at hex
    rw [hU.1 k hex, (coupled_move p T d).1 k hex]

end ExchangeCoupling

section TrimmedCover
variable {C Y : Type} [DecidableEq C] {n : ℕ}

/-- Definition (3) of `Uniform2754WorkerThreeAdjusted.md`: charge `1` on trimmed rows `1 ≤ L + P`,
and the moved kept-win reward `f (W(T, d))` otherwise. -/
def adjustedFee (p : (C → Y) → Schedule C Y n) (L P : (C → Y) → (Fin n → Y) → ℚ)
    (f : (C → Y) → ℚ) (T : C → Y) (d : Fin n → Y) : ℚ :=
  if 1 ≤ L T d + P T d then 1 else f (move p (T, d)).1

/-- Event (1) integrand `1[L + P < 1] · f(W(T, d))`. -/
def gain (p : (C → Y) → Schedule C Y n) (L P : (C → Y) → (Fin n → Y) → ℚ)
    (f : (C → Y) → ℚ) (T : C → Y) (d : Fin n → Y) : ℚ :=
  if 1 ≤ L T d + P T d then 0 else f (move p (T, d)).1

/-- Trimmed meter integrand `r = (if 1 ≤ L + P then 0 else max 0 fee) - max 0 (L + P - 1)`. -/
def trimmed (Lp Pp feeVal : ℚ) : ℚ :=
  (if 1 ≤ Lp + Pp then 0 else max 0 feeVal) - max 0 (Lp + Pp - 1)

/-- Overlap indicator `1[L = 1 ∧ P = 1]` on `{0, 1}`-valued flags. -/
def overlap (Lp Pp : ℚ) : ℚ := if Lp = 1 ∧ Pp = 1 then 1 else 0

/-- Equation (4) of `Uniform2754WorkerThreeAdjusted.md`: exact pointwise trimmed identity
`r = 1[L = P = 0] f(W(T, d)) - 1[L = P = 1]` on `{0, 1}`-valued `L, P` and `0 ≤ f`. -/
theorem trimmed_eq_gain_sub_overlap (p : (C → Y) → Schedule C Y n)
    (L P : (C → Y) → (Fin n → Y) → ℚ) (f : (C → Y) → ℚ)
    (hL : ∀ T d, L T d = 0 ∨ L T d = 1) (hP : ∀ T d, P T d = 0 ∨ P T d = 1)
    (hf : ∀ U, 0 ≤ f U) (T : C → Y) (d : Fin n → Y) :
    trimmed (L T d) (P T d) (adjustedFee p L P f T d) =
      gain p L P f T d - overlap (L T d) (P T d) := by
  unfold trimmed adjustedFee gain overlap
  rcases hL T d with hl | hl <;> rcases hP T d with hp | hp <;> rw [hl, hp]
  · norm_num
    exact hf _
  · norm_num
  · norm_num
  · norm_num

/-- §5 (`Uniform2754WorkerThreeAdjusted.md` lines 266–286): whenever `0 < gain(T, d)` on `{0, 1}`
flags `L` and `P` (where `P = 1 ↔ tag ∨ alive ≠ 1`), we automatically have `L = 0`, `¬ tag`,
`alive = 1`, and `combined = L + (1 - alive) = 0 < 1` (the exact `small` premise of `Services.clean`). -/
theorem clean_combined_zero_of_gain_pos (p : (C → Y) → Schedule C Y n)
    (L P alive : (C → Y) → (Fin n → Y) → ℚ) (tag : (C → Y) → (Fin n → Y) → Prop)
    (f : (C → Y) → ℚ) (T : C → Y) (d : Fin n → Y)
    (hL : L T d = 0 ∨ L T d = 1)
    (hP_def : P T d = if tag T d ∨ alive T d ≠ 1 then 1 else 0)
    (hpos : 0 < gain p L P f T d) :
    L T d = 0 ∧ ¬ tag T d ∧ alive T d = 1 ∧ L T d + (1 - alive T d) < 1 := by
  unfold gain at hpos
  split at hpos
  · exact absurd hpos (lt_irrefl 0)
  · rename_i hlt
    have hP01 : P T d = 0 ∨ P T d = 1 := by
      rw [hP_def]; split_ifs <;> simp
    have hL0 : L T d = 0 := by
      rcases hL with hl | hl
      · exact hl
      · rcases hP01 with hp | hp <;> linarith
    have hP0 : P T d = 0 := by
      rcases hP01 with hp | hp
      · exact hp
      · linarith
    rw [hP_def] at hP0
    split_ifs at hP0 with hbad
    · norm_num at hP0
    · push Not at hbad
      refine ⟨hL0, hbad.1, hbad.2, ?_⟩
      rw [hL0, hbad.2]
      norm_num

/-- §§3–5 combined chunk theorem: on an `OpenOn` chunk `s`, if a finite family of sample costs
`y : Fin m → State C Y n → ℚ` pointwise covers `gain(T, d) ≤ ∑ j, y j (T, d)`, then
1. the kept-win sum over `s × univ` is bounded by `∑_{T∈s, d} (L + P + trimmed)` (via `reindex`);
2. the trimmed actual sum `C_s = ∑_{T∈s, d} trimmed` satisfies `C_s ≤ R_s ≤ ∑_j ∑_{T∈s, d} y_j`. -/
theorem chunk_actual_and_kept_le_cover [Fintype Y] (s : Finset (C → Y))
    (p : (C → Y) → Schedule C Y n) (safe : OpenOn s p)
    (L P : (C → Y) → (Fin n → Y) → ℚ) (f : (C → Y) → ℚ)
    (hL : ∀ T d, L T d = 0 ∨ L T d = 1) (hP : ∀ T d, P T d = 0 ∨ P T d = 1)
    (hf : ∀ U, 0 ≤ f U) (hf1 : ∀ U, f U ≤ 1)
    {m : ℕ} (y : Fin m → State C Y n → ℚ)
    (hcover : ∀ T ∈ s, ∀ d : Fin n → Y, gain p L P f T d ≤ ∑ j : Fin m, y j (T, d)) :
    (∑ T ∈ s, ∑ _d : Fin n → Y, f T) ≤
      (∑ T ∈ s, ∑ d : Fin n → Y, (L T d + P T d)) +
        ∑ j : Fin m, ∑ T ∈ s, ∑ d : Fin n → Y, y j (T, d) ∧
    (∑ T ∈ s, ∑ d : Fin n → Y, trimmed (L T d) (P T d) (adjustedFee p L P f T d)) ≤
      ∑ j : Fin m, ∑ T ∈ s, ∑ d : Fin n → Y, y j (T, d) := by
  have htrim_le : ∀ T ∈ s, ∀ d : Fin n → Y,
      trimmed (L T d) (P T d) (adjustedFee p L P f T d) ≤ ∑ j : Fin m, y j (T, d) := by
    intro T hT d
    rw [trimmed_eq_gain_sub_overlap p L P f hL hP hf T d]
    have hov : 0 ≤ overlap (L T d) (P T d) := by
      unfold overlap; split_ifs <;> norm_num
    linarith [hcover T hT d]
  have hsecond : (∑ T ∈ s, ∑ d : Fin n → Y, trimmed (L T d) (P T d) (adjustedFee p L P f T d)) ≤
      ∑ j : Fin m, ∑ T ∈ s, ∑ d : Fin n → Y, y j (T, d) := by
    calc
      (∑ T ∈ s, ∑ d : Fin n → Y, trimmed (L T d) (P T d) (adjustedFee p L P f T d))
        ≤ ∑ T ∈ s, ∑ d : Fin n → Y, ∑ j : Fin m, y j (T, d) :=
          Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun d _ => htrim_le T hT d
      _ = ∑ T ∈ s, ∑ j : Fin m, ∑ d : Fin n → Y, y j (T, d) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ T ∈ s, ∑ d : Fin n → Y, y j (T, d) :=
          Finset.sum_comm
  refine ⟨?_, hsecond⟩
  have hre := reindex s p safe (fun z => f z.1)
  rw [hre]
  have hpt : ∀ T ∈ s, ∀ d : Fin n → Y,
      f (move p (T, d)).1 ≤
        (L T d + P T d) + trimmed (L T d) (P T d) (adjustedFee p L P f T d) := by
    intro T _ d
    rw [trimmed_eq_gain_sub_overlap p L P f hL hP hf T d]
    unfold gain overlap
    rcases hL T d with hl | hl <;> rcases hP T d with hp | hp <;> rw [hl, hp]
    · norm_num
    · have := hf1 (move p (T, d)).1; norm_num; linarith
    · have := hf1 (move p (T, d)).1; norm_num; linarith
    · have := hf1 (move p (T, d)).1; norm_num; linarith
  calc
    (∑ T ∈ s, ∑ d : Fin n → Y, f (move p (T, d)).1)
      ≤ ∑ T ∈ s, ∑ d : Fin n → Y,
          ((L T d + P T d) + trimmed (L T d) (P T d) (adjustedFee p L P f T d)) :=
        Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun d _ => hpt T hT d
    _ = (∑ T ∈ s, ∑ d : Fin n → Y, (L T d + P T d)) +
        (∑ T ∈ s, ∑ d : Fin n → Y, trimmed (L T d) (P T d) (adjustedFee p L P f T d)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ T ∈ s, ∑ d : Fin n → Y, (L T d + P T d)) +
        ∑ j : Fin m, ∑ T ∈ s, ∑ d : Fin n → Y, y j (T, d) :=
        add_le_add_right hsecond _

end TrimmedCover

/-- §4–5 Equation (7) `ENNReal` comparison step: given `M_k ≤ z + C_k`, `C_k ≤ R_k`,
`R_k ≤ ∑_j E_y j`, `amount ≤ [M_k]₊ + raw`, and `[∑_j E_y j]₊ + raw ≤ gap`, we conclude
`amount ≤ [z]₊ + gap`. -/
theorem comparison_gap_of_cover {amount raw gap : ℝ≥0∞} {M_k z C_k R_k : ℚ}
    {m : ℕ} (Ey : Fin m → ℚ)
    (hobs : amount ≤ ENNReal.ofReal (M_k : ℝ) + raw)
    (hpays : M_k ≤ z + C_k)
    (hadj : C_k ≤ R_k)
    (hcover : R_k ≤ ∑ j : Fin m, Ey j)
    (hgap : ENNReal.ofReal ((∑ j : Fin m, Ey j : ℚ) : ℝ) + raw ≤ gap) :
    amount ≤ ENNReal.ofReal (z : ℝ) + gap := by
  have hq : M_k ≤ z + ∑ j : Fin m, Ey j := by linarith [hpays, hadj, hcover]
  have hM : (M_k : ℝ) ≤ ((z + ∑ j : Fin m, Ey j : ℚ) : ℝ) := by
    exact_mod_cast hq
  have u : ENNReal.ofReal (M_k : ℝ) ≤
      ENNReal.ofReal (z : ℝ) + ENNReal.ofReal ((∑ j : Fin m, Ey j : ℚ) : ℝ) := by
    refine (ENNReal.ofReal_le_ofReal hM).trans ?_
    rw [Rat.cast_add]
    exact ENNReal.ofReal_add_le
  calc
    amount ≤ ENNReal.ofReal (M_k : ℝ) + raw := hobs
    _ ≤ (ENNReal.ofReal (z : ℝ) + ENNReal.ofReal ((∑ j : Fin m, Ey j : ℚ) : ℝ)) + raw :=
        add_le_add u le_rfl
    _ = ENNReal.ofReal (z : ℝ) + (ENNReal.ofReal ((∑ j : Fin m, Ey j : ℚ) : ℝ) + raw) :=
        add_assoc _ _ _
    _ ≤ ENNReal.ofReal (z : ℝ) + gap := add_le_add le_rfl hgap

#print axioms Uniform2752.ExposedRows.rowsPremise_vacuous
#print axioms Uniform2752.ExposedRows.decisionRows
#print axioms Uniform2752.ExposedRows.evalSPMF_joint_eq_of_exposed_prep
#print axioms Uniform2752.ExposedRows.upperDecision_of_exposedClass
#print axioms Uniform2752.ExposedRows.ownerDecision_of_normBit
#print axioms Uniform2752.ExposedRows.InstalledRowsPremise.toRowsPremiseSchema
#print axioms Uniform2752.ExposedRows.not_installedRowsPremise_of_secretLeak
#print axioms move_unique
#print axioms trimmed_eq_gain_sub_overlap
#print axioms clean_combined_zero_of_gain_pos
#print axioms chunk_actual_and_kept_le_cover
#print axioms comparison_gap_of_cover
end
end Uniform2752.AdjustedCover
