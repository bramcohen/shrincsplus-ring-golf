import ReaderInstalledRead2752
import ReaderInstalledNode2752

/-! See ReaderInstalledProducer2752 §29. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}

open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (seedNode)

structure Genuine (H : Hash) (sk : SecretKey) (u : Loc → Lab) : Prop where
  seed : ∀ l, form l = .seed →
    Unpack.node (u l).val = seedNode (H (deepQuery (seedCell sk l)))
  unary : ∀ l a, form l = .unary a →
    Unpack.node (u l).val = Unary.decode (H (deepQuery (l,u a,0)))
      (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131)
  pair : ∀ l a b, form l = .pair a b →
    Unpack.node (u l).val = Unary.decode (H (deepQuery (l,u a,u b))) 131

theorem formSeed {l : Loc} (e : l.2.1.val = 45 ∧ l.2.2.2.val = 35) :
    form l = .seed := by
  unfold form kind
  rw [if_neg (show ¬ ¬ (proto (fun _ => 0)).siteOK l.2.1 l.2.2.1 from
    fun no => no True.intro),if_pos e]

theorem pairNotTop {l a b : Loc} (e : form l = .pair a b) : l.2.1.val ≠ 45 := by
  unfold form kind at e
  split_ifs at e <;> cases e
  have h : l.2.2.2 = Bottom.cap l.2.1 ∧ l.2.1.val < 45 := by assumption
  exact h.2.ne

theorem genuine (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ c, deepQuery c ∈ D) : Genuine H sk (U S h) := by
  have step (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
      Unpack.node (U S h l).val = Unary.decode (H (packet (U S h) l))
        (if l.2.1.val = 45 ∧ l.2.2.2.val = 34 then 135 else 131) := by
    have atL := unfoldU S h l
    rw [reply,if_neg ns,if_neg ok,← readDeep a keep cover l ok ns] at atL
    rw [atL]
    exact deepReplyNode l _ (fun hit => ns (formSeed hit))
  constructor
  · intro l shape
    have atL := unfoldU S h l
    rw [reply,if_pos shape] at atL
    rw [atL,readSeed a keep cover l shape]
    exact deepSeedNode l _ (seed_indices shape)
  · intro l m shape
    have e := step l (by rw [shape]; intro bad; cases bad)
      (by rw [shape]; intro bad; cases bad)
    unfold packet operands gen at e
    rw [show kind (proto (U S h)) l = form l from rfl,shape] at e
    exact e
  · intro l m n shape
    have e := step l (by rw [shape]; intro bad; cases bad)
      (by rw [shape]; intro bad; cases bad)
    unfold packet operands gen at e
    rw [show kind (proto (U S h)) l = form l from rfl,shape,
      if_neg (fun hit : l.2.1.val = 45 ∧ l.2.2.2.val = 34 => pairNotTop shape hit.1)] at e
    exact e

#print axioms formSeed
#print axioms pairNotTop
#print axioms genuine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
