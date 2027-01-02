import Uniform2752CoupledSchema

/-! The §3.2 rule on the deep set and the two forms (Uniform2754WorkerThreeDeepRead.md §§2.2,
3.2 and 4.1), as a `Schema`.

A deep location is `λ = (p, j, i, e)`, and a deep cell is `Bottom.packet λ x y`.  `kind λ` gives the
row of the §2.2 table: a seed at `(45, i, 35)`; a unary at degrees below the cap, with input
`(j, i, e+1)`; a pair at the cap of a row below 45, with the two degree-zero children of row
`j+1`; out of the deep set otherwise (or where `siteOK` fails).  The availability set `avail`
(𝒞) is a parameter.

* The rule.  At a seed: `none` (tape word).  At another deep cell: `none` if a required input is
  missing from 𝒞, or if the submitted operands differ from the genuine ones `gen λ`; otherwise
  the prepared word `D λ (U λ)`.  At a non-deep form (`Form` of PlayerPathPolicy): the background
  word.  Elsewhere: `other`, the part left to Physical menu §4 and the remaining families.
* `Ndeep`: deep cells that are seeds or have non-genuine operands.  `N0 = Ndeep ∪ N1`, where
  `N1` is the free set of `other`.
* `DeepEvent i`: at step `i`, a first read of a deep cell whose first missing required input
  (left before right) has its submitted operand equal to `U μ`.  This is the deep part of the
  §4.1 observer.  `InputEvent = DeepEvent ∨ OtherEvent`.
* `free_none : FreeNone`, `rule_off : RuleOff`, and `coupled_deep : Coupled` for the service.

Named assumptions left:
* `Prescribed` (§2.2): the table word at a genuine non-seed deep cell is `D λ (U λ)`.
* `BgForm` (§2.1): at a non-genuine non-deep form, the table word is the background word.
* `OtherDisj`, `OtherFree` and `OtherOff`: the `other` part (Physical menu §4 for Bₚ, the
  message family, background at ordinary addresses) is disjoint from the deep cells and forms,
  answers `none` on `N1`, and gives the table word off `N1` with no `OtherEvent`.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)



variable {sz : Sizes} {K : Type}

abbrev Loc := Uniform2754.Calls.Wire.Position × Bottom.Row × Bottom.Site × Bottom.Degree
abbrev Lab := Uniform2754.Calls.Wire.Label
abbrev DCell := Loc × Lab × Lab

instance : Finite Bottom.Row :=
  Finite.of_injective (fun j : Bottom.Row => (⟨j.val, by omega⟩ : Fin 46))
    (fun a b e => Subtype.ext (by simpa using congrArg Fin.val e))

inductive Kind where
  | seed
  | unary (μ : Loc)
  | pair (l r : Loc)
  | out

/-- The data of the rule.  None of it reads the tape. -/
structure Deep (sz : Sizes) (K : Type) where
  siteOK : Bottom.Row → Bottom.Site → Prop
  avail : History sz → Loc → Bool
  U : Loc → Lab
  D : Loc → Lab → BitVec 256
  bg : Query → BitVec 256
  other : History sz → Query → View (K × Coord) → Option (BitVec 256)
  grant : History sz → Message → K × Coord → Bool
  sign : History sz → Message → View (K × Coord) → Option (Signature sz)

variable (Δ : Deep sz K)

/-- The row of the §2.2 table at a location. -/
def kind (l : Loc) : Kind :=
  if ¬ Δ.siteOK l.2.1 l.2.2.1 then .out
  else if l.2.1.val = 45 ∧ l.2.2.2.val = 35 then .seed
  else if h : l.2.2.2.val < (Bottom.cap l.2.1).val then
    .unary (l.1, l.2.1, l.2.2.1, ⟨l.2.2.2.val + 1, by have := (Bottom.cap l.2.1).isLt; omega⟩)
  else if h2 : l.2.2.2 = Bottom.cap l.2.1 ∧ l.2.1.val < 45 then
    .pair (l.1, ⟨l.2.1.val + 1, by have := l.2.1.property; omega⟩, Bottom.child l.2.2.1 false, 0)
      (l.1, ⟨l.2.1.val + 1, by have := l.2.1.property; omega⟩, Bottom.child l.2.2.1 true, 0)
  else .out

/-- The genuine operands. -/
def gen (l : Loc) : Lab × Lab :=
  match kind Δ l with
  | .unary μ => (Δ.U μ, 0)
  | .pair a b => (Δ.U a, Δ.U b)
  | _ => (0, 0)

/-- The first required input missing from 𝒞, left before right, with the submitted operand in
its slot. -/
def miss (es : History sz) (c : DCell) : Option (Loc × Lab) :=
  match kind Δ c.1 with
  | .unary μ => if Δ.avail es μ then none else some (μ, c.2.1)
  | .pair a b => if ¬ Δ.avail es a then some (a, c.2.1)
      else if ¬ Δ.avail es b then some (b, c.2.2) else none
  | _ => none

theorem miss_unavailable {es : History sz} {c : DCell} {l : Loc} {y : Lab}
    (missing : miss Δ es c = some (l, y)) : Δ.avail es l = false := by
  unfold miss at missing
  split at missing
  · split at missing
    · cases missing
    · next absent =>
      cases missing
      exact Bool.eq_false_iff.mpr absent
  · split at missing
    · next absent =>
      cases missing
      exact Bool.eq_false_iff.mpr absent
    · split at missing
      · next absent =>
        cases missing
        exact Bool.eq_false_iff.mpr absent
      · cases missing
  · cases missing

theorem miss_gen {es : History sz} {c : DCell} (g : c.2 = gen Δ c.1) {μ : Loc} {o : Lab}
    (e : miss Δ es c = some (μ, o)) : o = Δ.U μ := by
  obtain ⟨l, xo, yo⟩ := c
  simp only at g
  unfold miss at e
  unfold gen at g
  simp only at e
  split at e
  · next μ' hk =>
    rw [hk] at g
    split at e
    · cases e
    · cases e
      exact (Prod.ext_iff.mp g).1
  · next a b hk =>
    rw [hk] at g
    split at e
    · cases e
      exact (Prod.ext_iff.mp g).1
    · split at e
      · cases e
        exact (Prod.ext_iff.mp g).2
      · cases e
  · cases e

/-- The query of a deep cell. -/
def cellVal (c : DCell) : ℕ := (Bottom.packet c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2.1 c.2.2).val

/-- The decoded deep cell of a query, if any. -/
def deepAt (q : Query) : Option DCell :=
  @dite _ (∃ c : DCell, kind Δ c.1 ≠ .out ∧ q.1 = 0 ∧ cellVal c = q.2.toNat)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

theorem deepAt_some {q : Query} {c : DCell} (e : deepAt Δ q = some c) :
    kind Δ c.1 ≠ .out ∧ q.1 = 0 ∧ cellVal c = q.2.toNat := by
  unfold deepAt at e
  split at e
  · next h => cases e; exact h.choose_spec
  · cases e

def deepRule (es : History sz) (c : DCell) : Option (BitVec 256) :=
  @ite _ ((kind Δ c.1 = .seed) ∨ miss Δ es c ≠ none ∨ c.2 ≠ gen Δ c.1)
    (Classical.propDecidable _) none (some (Δ.D c.1 (Δ.U c.1)))

def rule (es : History sz) (q : Query) (v : View (K × Coord)) : Option (BitVec 256) :=
  match deepAt Δ q with
  | some c => deepRule Δ es c
  | none => if Form q then some (Δ.bg q) else Δ.other es q v

def schema : Schema sz K := ⟨Δ.grant, Δ.sign, rule Δ⟩

/-- A free deep cell: a seed, or non-genuine operands. -/
def FreeDeep (q : Query) : Prop :=
  ∃ c, deepAt Δ q = some c ∧ (kind Δ c.1 = .seed ∨ c.2 ≠ gen Δ c.1)

theorem query_eq {q : Query} (h0 : q.1 = 0) {v : ℕ} (hv : v < 2^512) (e : v = q.2.toNat) :
    q = ⟨0, BitVec.ofNat _ v⟩ := by
  obtain ⟨m, b⟩ := q
  simp only at h0
  subst h0
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← e]
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hv (by norm_num))).symm

theorem freeDeep_finite : {q : Query | FreeDeep Δ q}.Finite := by
  apply Set.Finite.subset (Set.finite_range (fun c : DCell => (⟨0, BitVec.ofNat _ (cellVal c)⟩ : Query)))
  rintro q ⟨c, e, -⟩
  obtain ⟨-, h0, hv⟩ := deepAt_some Δ e
  exact ⟨c, (query_eq h0 (Bottom.packet _ _ _ _ _ _).isLt hv).symm⟩

def Ndeep : Finset Query := (freeDeep_finite Δ).toFinset

theorem mem_Ndeep {q : Query} : q ∈ Ndeep Δ ↔ FreeDeep Δ q := by
  unfold Ndeep
  rw [Set.Finite.mem_toFinset]
  rfl

variable (N1 : Finset Query)

def N0 : Finset Query := Ndeep Δ ∪ N1

variable (x : K × Coord → Label)

/-- **Named assumption.**  The free set of `other` holds no deep cell and no form. -/
def OtherDisj : Prop := ∀ q ∈ N1, deepAt Δ q = none ∧ ¬ Form q

/-- **Named assumption.**  `other` answers `none` on its free set. -/
def OtherFree : Prop :=
  ∀ (es : History sz) (q : Query) (rel : K × Coord → Bool), q ∈ N1 →
    Δ.other es q (PublicRun.visible x rel) = none

theorem free_none (dj : OtherDisj Δ N1) (of : OtherFree Δ N1 x) :
    FreeNone (schema Δ) (N0 Δ N1) x := by
  intro es q rel m
  show rule Δ es q _ = none
  unfold N0 at m
  rw [Finset.mem_union] at m
  rcases m with m | m
  · obtain ⟨c, e, fr⟩ := (mem_Ndeep Δ).mp m
    unfold rule
    rw [e]
    simp only
    unfold deepRule
    rw [if_pos (by
      rcases fr with s | g
      · exact .inl s
      · exact .inr (.inr g))]
  · obtain ⟨dn, nf⟩ := dj q m
    unfold rule
    rw [dn]
    simp only
    rw [if_neg nf]
    exact of es q rel m

variable {n : ℕ} (t : Raw sz Bool) (sk : SecretKey) (d : Tp n) (OtherEvent : ℕ → Prop)

/-- The deep part of the §4.1 input observer at step `i`. -/
def DeepEvent (i : ℕ) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool)
    (c : DCell) (μ : Loc),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      deepAt Δ q = some c ∧ miss Δ es c = some (μ, Δ.U μ)

def InputEvent (i : ℕ) : Prop := DeepEvent Δ x t d i ∨ OtherEvent i

variable (T : Query → BitVec 256)

/-- **Named assumption** (§2.2).  At a genuine non-seed deep cell the table word is the prepared
word at its retained part. -/
def Prescribed : Prop :=
  ∀ q c, deepAt Δ q = some c → kind Δ c.1 ≠ .seed → c.2 = gen Δ c.1 → T q = Δ.D c.1 (Δ.U c.1)

/-- **Named assumption** (§2.1).  At a non-genuine form outside the deep set the table word is the
background word. -/
def BgForm : Prop := ∀ q, deepAt Δ q = none → Form q → ¬ Gen sk q → T q = Δ.bg q

/-- **Named assumption** (Physical menu §4, message family, ordinary background).  `other` gives
the table word at a common first read outside the deep cells, forms and `N1`, when not genuine
and with no `OtherEvent`. -/
def OtherOff (pg : Programs sz) (h : Hash) : Prop :=
  ∀ i < n, real pg sk h ((schema Δ).service d) t i = Run ((schema Δ).service d) t x i →
    ∀ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) → cached q es = none →
      deepAt Δ q = none → ¬ Form q → q ∉ N1 → ¬ Gen sk q → ¬ OtherEvent i →
      Δ.other es q (PublicRun.visible x rel) = some (T q)

theorem rule_off (pg : Programs sz) (h : Hash) (pr : Prescribed Δ T) (bf : BgForm Δ sk T)
    (oo : OtherOff Δ N1 x t sk d OtherEvent T pg h) :
    RuleOff (schema Δ) (N0 Δ N1) t x sk pg h T d (InputEvent Δ x t d OtherEvent) := by
  intro i hi ei q k es rel hz cn nm g ne
  show rule Δ es q _ = some (T q)
  unfold N0 at nm
  rw [Finset.mem_union, not_or] at nm
  obtain ⟨nd, n1⟩ := nm
  cases e : deepAt Δ q with
  | some c =>
    have nf : ¬ FreeDeep Δ q := fun f => nd ((mem_Ndeep Δ).mpr f)
    have ns : kind Δ c.1 ≠ .seed := fun s => nf ⟨c, e, .inl s⟩
    have gc : c.2 = gen Δ c.1 := by
      by_contra gn
      exact nf ⟨c, e, .inr gn⟩
    unfold rule
    rw [e]
    simp only
    unfold deepRule
    cases mc : miss Δ es c with
    | some mo =>
      obtain ⟨μ, o⟩ := mo
      have ou := miss_gen Δ gc mc
      subst ou
      exact absurd (.inl ⟨q, k, es, rel, c, μ, hz, cn, e, mc⟩) ne
    | none =>
      rw [if_neg (by
        rintro (s | m | g')
        · exact ns s
        · exact m rfl
        · exact g' gc)]
      rw [pr q c e ns gc]
  | none =>
    unfold rule
    rw [e]
    simp only
    by_cases f : Form q
    · rw [if_pos f, bf q e f g]
    · rw [if_neg f]
      exact oo i hi ei q k es rel hz cn e f n1 g (fun o => ne (.inr o))

/-- `Coupled` for the §3.2 service with the deep rule. -/
theorem coupled_deep (pg : Programs sz) (dj : OtherDisj Δ N1) (of : OtherFree Δ N1 x)
    (pr : Prescribed Δ T) (bf : BgForm Δ sk T)
    (oo : OtherOff Δ N1 x t sk d OtherEvent T
      pg (destS (schema Δ) (N0 Δ N1) t x sk T d)) :
    Coupled pg sk (destS (schema Δ) (N0 Δ N1) t x sk T d) ((schema Δ).service d) t x
      (InputEvent Δ x t d OtherEvent) n :=
  coupled_schema (schema Δ) (N0 Δ N1) t x sk (free_none Δ N1 x dj of) pg T d _
    (rule_off Δ N1 x t sk d OtherEvent T pg _ pr bf oo)

#print axioms miss_unavailable
#print axioms free_none
#print axioms rule_off
#print axioms coupled_deep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
