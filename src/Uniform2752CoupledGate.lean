import Uniform2752CoupledDeepRule

/-! The gated families of Uniform2754WorkerThreePhysicalMenu.md §4, generically.

A `Family` is a set of cells with a decoder from queries, the prescribed cells and their words,
and a tape-free answer `ans`.  `ans` gives `none` (tape word) or a word.  It has two local laws:
* `free_law`: at a cell that is not prescribed, `ans` is `none`;
* `presc_law`: at a prescribed cell, if `ans` does not give the prescribed word, the family's
  test `Hit` fires.
This is the shape of §4.1 (quarter pairs), §4.2 (middle calls), §4.3 (recorded words), and of
the deep rule of DeepRead §3.2.

`gateOther fams bg` answers a query with the family that decodes it, else with the background
word.  `N1` is the set of non-prescribed decoded cells, and `OtherEvent` is a first read with a
family hit.  For a `Deep` datum with `Δ.other = gateOther fams bg`:
* `other_disj`, `other_free`, `other_off` discharge `OtherDisj`, `OtherFree`, `OtherOff` of
  `Uniform2752CoupledDeepRule`;
* `coupled_gate`: `Coupled` for the service.

Named assumptions left:
* `GateDisj`: a decoded cell is not a deep cell or a form.
* `TableWord` (the installs of Physical menu §3): the table word at a prescribed decoded cell is
  its word.
* `Background` (§2.1): at a non-genuine query outside the deep cells, forms and families, the
  table word is the background word.
* For each family, its own laws are fields; the instances prove them.
* Inherited by `coupled_gate` from `Uniform2752CoupledDeepRule`: `Prescribed` (§2.2, the table word
  at a genuine non-seed deep cell) and `BgForm` (§2.1, the table word at a non-genuine non-deep
  form).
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

/-- A gated family. -/
structure Family (sz : Sizes) (K : Type) where
  C : Type
  fin : Finite C
  decode : Query → Option C
  enc : C → Query
  dec_enc : ∀ q c, decode q = some c → q = enc c
  Presc : C → Prop
  word : C → BitVec 256
  ans : History sz → C → View (K × Coord) → Option (BitVec 256)
  Hit : History sz → C → View (K × Coord) → Prop
  free_law : ∀ es c v, ¬ Presc c → ans es c v = none
  presc_law : ∀ es c v, Presc c → ans es c v ≠ some (word c) → Hit es c v

instance (F : Family sz K) : Finite F.C := F.fin

variable {m : ℕ} (fams : Fin m → Family sz K)

abbrev GCell := Σ k : Fin m, (fams k).C

/-- The family that decodes a query, and its cell. -/
def gateAt (q : Query) : Option (GCell fams) :=
  @dite _ (∃ k : Fin m, ∃ c, (fams k).decode q = some c) (Classical.propDecidable _)
    (fun h => some ⟨h.choose, h.choose_spec.choose⟩) (fun _ => none)

theorem gateAt_some {q : Query} {s : GCell fams} (e : gateAt fams q = some s) :
    (fams s.1).decode q = some s.2 := by
  unfold gateAt at e
  split at e
  · next h => cases e; exact h.choose_spec.choose_spec
  · cases e

variable (bg : Query → BitVec 256)

def gateOther (es : History sz) (q : Query) (v : View (K × Coord)) : Option (BitVec 256) :=
  match gateAt fams q with
  | some s => (fams s.1).ans es s.2 v
  | none => some (bg q)

def FreeGate (q : Query) : Prop := ∃ s, gateAt fams q = some s ∧ ¬ (fams s.1).Presc s.2

theorem freeGate_finite : {q : Query | FreeGate fams q}.Finite := by
  apply Set.Finite.subset (Set.finite_range (fun s : GCell fams => (fams s.1).enc s.2))
  rintro q ⟨s, e, -⟩
  exact ⟨s, ((fams s.1).dec_enc q s.2 (gateAt_some fams e)).symm⟩

def N1 : Finset Query := (freeGate_finite fams).toFinset

theorem mem_N1 {q : Query} : q ∈ N1 fams ↔ FreeGate fams q := by
  unfold N1
  rw [Set.Finite.mem_toFinset]
  rfl

variable (Δ : Deep sz K)

/-- **Named assumption.**  A decoded cell is not a deep cell and not a form. -/
def GateDisj : Prop := ∀ q s, gateAt fams q = some s → deepAt Δ q = none ∧ ¬ Form q

theorem other_disj (gd : GateDisj fams Δ) : OtherDisj Δ (N1 fams) := by
  intro q mq
  obtain ⟨s, e, -⟩ := (mem_N1 fams).mp mq
  exact gd q s e

variable (x : K × Coord → Label)

theorem other_free (ho : Δ.other = gateOther fams bg) : OtherFree Δ (N1 fams) x := by
  intro es q rel mq
  obtain ⟨s, e, np⟩ := (mem_N1 fams).mp mq
  rw [ho]
  unfold gateOther
  rw [e]
  exact (fams s.1).free_law es s.2 _ np

variable {n : ℕ} (t : Raw sz Bool) (sk : SecretKey) (d : Tp n)

/-- A first read with a family hit at step `i`. -/
def OtherEvent (i : ℕ) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool)
    (s : GCell fams),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      gateAt fams q = some s ∧ (fams s.1).Hit es s.2 (PublicRun.visible x rel)

variable (T : Query → BitVec 256)

/-- **Named assumption.**  The table word at a prescribed decoded cell is its word. -/
def TableWord : Prop := ∀ q s, gateAt fams q = some s → (fams s.1).Presc s.2 →
  T q = (fams s.1).word s.2

/-- **Named assumption.**  At a non-genuine query outside the deep cells, forms and families,
the table word is the background word. -/
def Background : Prop := ∀ q, deepAt Δ q = none → ¬ Form q → gateAt fams q = none →
  ¬ Gen sk q → T q = bg q

theorem other_off (pg : Programs sz) (h : Hash) (ho : Δ.other = gateOther fams bg)
    (tw : TableWord fams T) (bk : Background fams bg Δ sk T) :
    OtherOff Δ (N1 fams) x t sk d (OtherEvent fams Δ x t d) T pg h := by
  intro i hi ei q k es rel hz cn dn nf n1 g ne
  rw [ho]
  unfold gateOther
  cases e : gateAt fams q with
  | some s =>
    simp only
    have ps : (fams s.1).Presc s.2 := by
      by_contra np
      exact n1 ((mem_N1 fams).mpr ⟨s, e, np⟩)
    rw [tw q s e ps]
    by_contra a
    exact ne ⟨q, k, es, rel, s, hz, cn, e, (fams s.1).presc_law es s.2 _ ps a⟩
  | none =>
    simp only
    rw [bk q dn nf e g]

/-- `Coupled` for the service whose `other` part is the gate. -/
theorem coupled_gate (pg : Programs sz) (ho : Δ.other = gateOther fams bg)
    (gd : GateDisj fams Δ) (pr : Prescribed Δ T) (bf : BgForm Δ sk T)
    (tw : TableWord fams T) (bk : Background fams bg Δ sk T) :
    Coupled pg sk (destS (schema Δ) (N0 Δ (N1 fams)) t x sk T d) ((schema Δ).service d) t x
      (InputEvent Δ x t d (OtherEvent fams Δ x t d)) n :=
  coupled_deep Δ (N1 fams) x t sk d _ T pg (other_disj fams Δ gd) (other_free fams bg Δ x ho)
    pr bf (other_off fams bg Δ x t sk d T pg _ ho tw bk)

#print axioms other_off
#print axioms coupled_gate
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
