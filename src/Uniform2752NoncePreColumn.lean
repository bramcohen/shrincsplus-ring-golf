import Uniform2752NonceUpperReference
import Uniform2752NonceUpperRows
import Uniform2752NonceUpperMenu
/-! Finite pre-column formula. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open _root_.Uniform2752.Reader.PlaceLayers (cls total allSched all_placed)
open _root_.Uniform2752.Reader.Prep.Measure (Snapshot)
open _root_.Uniform2752.Reader.Prep (Draw)

def preBasis {C : Type} (raw : C → RawTable)
    (release : C → History size → Query → Bool) : UpperBasis C where
  ref b := UpperWalk.rawRef (raw b)
  key _ := 0
  decode _ := upperOperand
  release := release

section
variable {D : Finset Query} {coin : Draw} (u : Snapshot D coin) (hb : Bank.book ⊆ D)

def pulled (q : ↥D) := u.reference hb (u.moved hb q).val

theorem pulledEq (q : ↥D) : pulled u hb q = u.placed hb q.val :=
  ((allSched 0).placed_value (u.reference hb) q.val).symm

theorem atDistinguished (k : ℕ) (hk : k < total) (q : ↥D)
    (hq : q.val = (allSched 0).tp k (u.placed hb)) :
    pulled u hb q = u.reference hb ((allSched 0).d0 k) := by
  rw [pulledEq,hq]
  exact all_placed 0 (u.reference hb) k hk

def PreColumn {C V : Type} (raw : C → RawTable) (release : C → History size → Query → Bool)
    (b : C) (d : Menu V) (tab : Tab D) : Prop :=
  u.raw = raw b ∧ d.operand = upperOperand ∧ d.upperRelease = release b ∧
  d.chainPacket = u.packet hb ∧
  ∀ q : ↥D, ∀ k, cls q.val = some k → u.packet hb q.val = q.val →
    tab q = pulled u hb q

theorem preOrigin {C V : Type} {raw : C → RawTable} {release : C → History size → Query → Bool}
    {b : C} {d : Menu V} {tab : Tab D} (h : PreColumn u hb raw release b d tab) :
    UpperOrigin (preBasis raw release) b d (extend D ∅ tab) := by
  obtain ⟨coeff,op,rel,pack,values⟩ := h
  refine ⟨op,rel,?_⟩
  have e := UpperWalk.recover u hb (extend D ∅ tab) (by
    intro q k hk phys
    have mem := hb (UpperWalk.bank (UpperWalk.step hk))
    simp only [extend,dif_pos mem]
    exact ((values ⟨q,mem⟩ k hk phys).trans (pulledEq u hb ⟨q,mem⟩)).symm)
  rw [coeff] at e
  exact fun q _ _ => congrFun (pack.trans e) q

#print axioms pulledEq
#print axioms atDistinguished
#print axioms preOrigin
end

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier rows Q sites × Half × Half → C)


variable (hb : Bank.book ⊆ D) (raw : C → RawTable) (release : C → History size → Query → Bool)

def BeforeColumns : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1),
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    ∃ (coin : Draw) (snap : Snapshot D coin),
      PreColumn snap hb raw release (base z) (rows t).menu (MemberTab.tab t)

theorem fromColumns (h : BeforeColumns rows Q sites back base hb raw release) :
    UpperRows rows Q sites back base (preBasis raw release) := by
  intro z u
  obtain ⟨coin,snap,e⟩ := h z u
  exact preOrigin snap hb e

#print axioms fromColumns
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
