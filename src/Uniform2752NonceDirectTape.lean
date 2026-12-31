import Uniform2752NonceDirectRelease
import ReaderPopSuppliers2752

/-! Fixed exterior and varying pre-exchange tape. See ReaderDirectTape2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.PM
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R]
    (Q : ℕ) (d : DirectData (Member F T a (domain a Q) R))
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))

abbrev tapePlan := plan (compiled (directRows d (bank a Q)) Q) (sites a Q)
abbrev tapeExterior :=
  Rows T a (domain a Q) R × Tables (domain a Q) × (tapePlan Q d).spare

def tapeReady (e : tapeExterior Q d) : Prop :=
  eligible F T a (domain a Q) R e.1

def insertTape : tapeExterior Q d × Tp (Q-6) ≃
    carrier (directRows d (bank a Q)) Q (sites a Q) where
  toFun z := ((tapePlan Q d).flatten (Q-6)).symm ((z.1.1,z.1.2.1,z.2),z.1.2.2)
  invFun w :=
    let x := (tapePlan Q d).flatten (Q-6) w
    ((x.1.1,x.1.2.1,x.2),x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem tapeUsable (e : tapeExterior Q d) (z : Tp (Q-6)) :
    (installedDraw (directRows d (bank a Q)) Q (sites a Q) b).usable
      (insertTape Q d (e,z)) ↔ tapeReady Q d e := Iff.rfl

theorem tapeSuffix (e : {e // tapeReady Q d e}) (z : Tp (Q-6)) :
    (installedDraw (directRows d (bank a Q)) Q (sites a Q) b).suffix
      ⟨insertTape Q d (e.val,z),(tapeUsable Q d b e.val z).mpr e.property⟩ = z := rfl

theorem directLinked (hN : Q-6 ≤ 2^127)
    (L : carrier (directRows d (bank a Q)) Q (sites a Q) → Half → Half → Prop)
    (hL_off : ∀ o i j, ¬ (installedDraw (directRows d (bank a Q)) Q (sites a Q) b).usable o →
      ¬ L o i j)
    (Nonterm : {e // tapeReady Q d e} → Half → Half → Fin (Q-6) → Tp (Q-6) → Prop)
    (PairEv : {e // tapeReady Q d e} → Half → Half → Fin (Q-6) → Fin (Q-6) → Tp (Q-6) → Prop)
    (hcov : ∀ (e : {e // tapeReady Q d e}) i j z, L (insertTape Q d (e.val,z)) i j →
      (∃ u, Nonterm e i j u z) ∨ ∃ v u : Fin (Q-6), v < u ∧ PairEv e i j v u z)
    (hnt : ∀ (e : {e // tapeReady Q d e}) i j (u : Fin (Q-6)),
      (∑ z : Tp (Q-6), ind (Nonterm e i j u z)) ≤
        Short2755.Windows.floorQ^2 * (Fintype.card (Tp (Q-6)) : ℚ))
    (hpair : ∀ (e : {e // tapeReady Q d e}) i j (v u : Fin (Q-6)), v < u →
      (∑ z : Tp (Q-6), ind (PairEv e i j v u z)) ≤
        Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) *
          (Fintype.card (Tp (Q-6)) : ℚ)) :
    (∑ o, ∑ i, ∑ j, ind (L o i j)) ≤
      ((Fintype.card (carrier (directRows d (bank a Q)) Q (sites a Q)) : ℚ) *
        (2^128 * 2^128)) * (6 * ((Q-6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2) := by
  have cost := hL_pop_of_preExchange (H := 2^128)
    (installedDraw (directRows d (bank a Q)) Q (sites a Q) b).usable
    (tapeReady Q d) (insertTape Q d) hN L (fun e z => (tapeUsable Q d b e z).mp)
    hL_off Nonterm PairEv hcov hnt hpair
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using cost

#print axioms tapeUsable
#print axioms tapeSuffix
#print axioms directLinked
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
