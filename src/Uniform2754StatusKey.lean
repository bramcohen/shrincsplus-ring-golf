import Uniform2754StatusPathCore
import Uniform2754StatusOverlay
import Assembly2752
import HonestQueryExtension
/-!
# Status §2.3: the key run is constant at fixed e

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`, §2.3 and §5.2 (Key).

The key run of `KeyEvidence` is its plan: the tree on its table, then three root calls. If
those queries avoid L, A and M, every oracle `Hₑ(U,r,Y)` gives the key output of the
exterior (`keygen_const`), so `pk` of §5.2 holds with the pk of §2.3 (`pk_field`). This uses
no comparison with the signer (Signer visit §2.2); the footprint facts `htable`, `hroot`
replace it.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)

namespace Outer
namespace Joint
namespace Services
namespace StatusClasses
open _root_.Alias29.U2752 (KeyEvidence)

/-! ## The key run reads no variable coordinate -/

/-- The base oracle of §2.2: the installed exterior with the variable coordinates `V`
(A and M of §2.1) replaced by `val`. -/
def rebase (ext : Hash) (V : Query → Prop) (val : Hash) : Hash := fun q =>
  if V q then val q else ext q

theorem overlay_rebase_off (ext : Hash) (V : Query → Prop) (val : Hash) (U : Table) (q : Query)
    (hq : ¬ (IsLocal q ∨ V q)) : overlay (rebase ext V val) U q = ext q := by
  unfold overlay rebase
  split
  · rename_i h
    rw [if_neg (fun hl => hq (Or.inl ⟨h, hl⟩)), if_neg (fun hv => hq (Or.inr hv))]
  · rw [if_neg (fun hv => hq (Or.inr hv))]

/-- A computation whose answers off `Var` determine its value. -/
def Avoids {α : Type} (Var : Query → Prop) (p : OracleComp HashSpec α) : Prop :=
  ∀ h₁ h₂ : Hash, (∀ q, ¬ Var q → h₁ q = h₂ q) → evalWithAnswerFn h₁ p = evalWithAnswerFn h₂ p

/-- §2.3 on the plan of `KeyEvidence`: if the tree table and every root call avoid `Var`,
the key output is the same at any two oracles agreeing off `Var`. -/
theorem keygen_const {s : Submission} {A : Type} (ke : KeyEvidence s A) (sk : SecretKey)
    (Var : Query → Prop) (htable : ∀ q ∈ ke.table sk, ¬ Var q)
    (hroot : ∀ a, ∀ q ∈ _root_.Alias29.Contest.footprint (liftM (ke.plan.root a) : OracleComp World _), ¬ Var q)
    : Avoids Var (_root_.Alias29.Contest.machinePrograms s .keygen sk) := by
  intro h₁ h₂ agree
  unfold _root_.Alias29.Contest.machinePrograms
  rw [evalWithAnswerFn_map, evalWithAnswerFn_map, ((ke.path sk).run ke.fits h₁).1,
    ((ke.path sk).run ke.fits h₂).1]
  have ht : evalWithAnswerFn h₁ (ke.plan.tree sk) = evalWithAnswerFn h₂ (ke.plan.tree sk) :=
    _root_.Alias29.Contest.eval_on_footprint _ fun q hq => agree q (htable q (ke.covers sk hq))
  simp only [ht]
  rw [_root_.Alias29.Contest.eval_on_footprint _ fun q hq => agree q (hroot _ q hq)]

/-! ## The `pk` field of §5.2 -/

variable {K ι : Type} (Q : ℕ) (S : K → Finset Table) (D : K → ι → Dispatch Q)
    (skAt : K → SecretKey) (ext : K → Hash) (V : K → Query → Prop)
    (val : K → ι → Starts → DigTab → Hash)
    (All : K → ι → Starts → DigTab → Table → Prop)

/-- The base at k,i,r,h: exterior of e with A, M filled from r and Y(i,h). -/
def baseAt (k : K) (i : ι) (r : Starts) (H : DigTab) : Hash := rebase (ext k) (V k) (val k i r H)

/-- §5.2 Key: the `pk` input of `valid_of_fields`. `hav` is `keygen_const` for the network's
programs; `hext` says the network's pk is the key output at the exterior when there is one
(§2.3, §3.2); `hAll` says `All` includes a key. -/
theorem pk_field
    (hav : ∀ k i U, Avoids (fun q => IsLocal q ∨ V k q) (((D k i).applyAt U).c.pg .keygen (skAt k)))
    (hext : ∀ k i U, (evalWithAnswerFn (ext k) (((D k i).applyAt U).c.pg .keygen (skAt k))).isSome →
      evalWithAnswerFn (ext k) (((D k i).applyAt U).c.pg .keygen (skAt k)) = some ((D k i).applyAt U).c.pk)
    (hAll : ∀ k i r H U, All k i r H U →
      (evalWithAnswerFn (oracleAt (baseAt ext V val) k i r H U)
        (((D k i).applyAt U).c.pg .keygen (skAt k))).isSome) :
    ∀ k i r H U, (D k i).wins (skAt k) (oracleAt (baseAt ext V val) k i r H) U ∧
        keepAt S All k i r H U →
      evalWithAnswerFn (oracleAt (baseAt ext V val) k i r H U)
        (((D k i).applyAt U).c.pg .keygen (skAt k)) = some ((D k i).applyAt U).c.pk := by
  intro k i r H U hw
  have hc := hav k i U (oracleAt (baseAt ext V val) k i r H U) (ext k)
    (fun q hq => overlay_rebase_off (ext k) (V k) (val k i r H) U q hq)
  have hs := hAll k i r H U hw.2.2
  rw [hc] at hs ⊢
  exact hext k i U hs

#print axioms keygen_const
#print axioms pk_field

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
