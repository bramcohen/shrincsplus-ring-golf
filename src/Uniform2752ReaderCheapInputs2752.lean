import Uniform2752ReaderLog
import Uniform2752ReaderPanels

/-!
# Cheap `ReaderInputs` fields on the integration line

Proves the exact types of the four `ReaderInputs` fields (`domain`, `rows`, `factors`, `panels`)
that require no new hypotheses:

- `domain` (1.1.1.3): `readerDomain a E := logDomain a ∪ E` satisfies `logDomain a ⊆ readerDomain a E`.
- `rows` (1.1.1.9): `reader_rows` constructs `RowsPremise D Ut Us Ub Uo` via the 4-decision graph
  over `avgKeys nu (Experiment.original D)` (matching `Ready2752.InstalledRows.checked`).
- `factors` (1.1.1.10): `reader_factors` instantiates `RowFactors` for constant rows `Ut..Uo`
  via `fixedFactors` with `K := Unit` and `κ := fun _ => ()`.
- `panels` (1.1.1.12): `reader_panels` lifts `Uniform2752ReaderPanels.panels` to
  `PhysicalTag SignerLog.sub.sizes Empty`, and `reader_panels_default` instantiates it with
  the concrete `defaultLeaf : ReaderLeaf`.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 SignerLog)
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open OracleComp
open scoped Classical
noncomputable section

/-- 1.1.1.3 (`ReaderInputs.domain`): any union containing `logDomain a`. -/
def readerDomain (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (E : Finset ShrincsGolf.Query) : Finset ShrincsGolf.Query :=
  logDomain a ∪ E

theorem reader_domain (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (E : Finset ShrincsGolf.Query) :
    logDomain a ⊆ readerDomain a E :=
  Finset.subset_union_left

/-- 1.1.1.9 (`ReaderInputs.rows`): `RowsPremise D Ut Us Ub Uo` via the 4-decision graph over
`avgKeys nu (Experiment.original D)`. -/
def reader_rows
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)) :
    RowsPremise D Ut Us Ub Uo :=
  let B₀ := (Fin 412 → Prop) × (Tail → Prop) × (Branch → Prop) × (P → Prop)
  let record : RawTable × Experiment.Seed D → B₀ := fun k =>
    (fun t => (Ut k.1 k.2.1).W t k.2.2,
     fun s => (Us k.1 k.2.1).W s k.2.2,
     fun b => (Ub k.1 k.2.1).W b k.2.2,
     fun p => (Uo k.1 k.2.1).W p k.2.2)
  let K := avgKeys nu (Experiment.original D)
  { B₀ := B₀
    record := record
    bt := fun v => v.1
    bs := fun v => v.2.1
    bb := fun v => v.2.2.1
    bo := fun v => v.2.2.2
    rec_top := fun _ _ _ _ => Iff.rfl
    rec_suffix := fun _ _ _ _ => Iff.rfl
    rec_branch := fun _ _ _ _ => Iff.rfl
    rec_owner := fun _ _ _ _ => Iff.rfl
    B := B₀
    keep := id
    joint := (fun k => (k, record k)) <$> K
    joint_fst := by
      rw [← LawfulFunctor.comp_map]
      exact LawfulFunctor.id_map _
    rec_keep := by
      intro z hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rfl }

/-- 1.1.1.10 (`ReaderInputs.factors`): `RowFactors` for constant rows `Ut..Uo`, with `K := Unit`
and `κ := fun _ => ()`. -/
def reader_factors
    (D : Finset ShrincsGolf.Query)
    (Ut : UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : OwnerRow (layoutDeep D)) :
    RowFactors (D := D) (K := Unit) (fun _ => ()) (fun _ _ => Ut) (fun _ _ => Us)
      (fun _ _ => Ub) (fun _ _ => Uo) :=
  fixedFactors Ut Us Ub Uo

/-- Concrete `Carry point2752` inhabitant (`point2752.T = 75723`). -/
def defaultCarry : Carry point2752 :=
  fun _ _ _ _ _ => ⟨0, Nat.zero_lt_succ 75722⟩

/-- Concrete inactive `Bid` inhabitant. -/
def defaultBid : Bid where
  row := ⟨0, Nat.zero_lt_succ 13⟩
  active := false
  target := fun _ => False

/-- Concrete `Desk images2752.sizes` inhabitant. -/
def defaultDesk : Desk images2752.sizes where
  back := 0
  selector := fun _ => 0
  payload := fun _ _ _ => none
  partialWord := fun _ _ => none
  bid := fun _ _ => defaultBid

/-- Concrete `ReaderLeaf` inhabitant. -/
def defaultLeaf : ReaderLeaf where
  carry := defaultCarry
  coins := fun _ => 0
  pk := 0
  desk := defaultDesk

/-- 1.1.1.12 (`ReaderInputs.panels`): `Uniform2752ReaderPanels.panels` at `I := Empty`. -/
def reader_panels {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) (leaf : T.B → ReaderLeaf) :
    T.B → PhysicalTag SignerLog.sub.sizes Empty :=
  panels D T leaf

/-- 1.1.1.12 (`ReaderInputs.panels`) instantiated with the concrete `defaultLeaf`. -/
def reader_panels_default {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) :
    T.B → PhysicalTag SignerLog.sub.sizes Empty :=
  panels D T (fun _ => defaultLeaf)

#print axioms reader_domain
#print axioms reader_rows
#print axioms reader_factors
#print axioms defaultLeaf
#print axioms reader_panels
#print axioms reader_panels_default

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
