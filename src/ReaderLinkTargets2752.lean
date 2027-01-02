import ReaderLinkSchedule2752
import ReaderResidual2752

/-! ReaderLinkTargets2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open Uniform2754.Compiler
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel Channel.Live

variable {α : Type} {rate : ℚ} (spec : Query → Option α)
    (test : α → BitVec 256 → Prop) (base : α)
    (small : ∀ a, ((univ.filter (test a)).card : ℚ) ≤ rate * 2^256)

include base small in
def liftTargets : Targets rate where
  values q := match q.bind spec with
    | none => ∅
    | some a => (univ.filter (test a)).image BitVec.toFin
  bound := by
    intro q
    rw [mul_comm (2^256 : ℚ)]
    cases e : q.bind spec with
    | none =>
      simp only [card_empty, Nat.cast_zero]
      exact (Nat.cast_nonneg _).trans (small base)
    | some a =>
      apply le_trans _ (small a)
      exact Nat.cast_le.mpr card_image_le

theorem mem_lift {q : Query} {a : α} (hit : spec q = some a) (w : BitVec 256) :
    w.toFin ∈ (liftTargets spec test base small).values (some q) ↔ test a w := by
  simp only [liftTargets, Option.bind, hit, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v,h,eq⟩
    have same : v = w := congrArg BitVec.ofFin eq
    exact same ▸ h
  · exact fun h => ⟨w,h,rfl⟩

def test2 (a : ℕ × ℕ) (w : BitVec 256) : Prop :=
  w.toNat % 2^119 = a.1 ∧ ((w.toNat / 2^128) % 2^64) % 131 = a.2

def test3 (a : ℕ) (w : BitVec 256) : Prop := w.toNat % (2^128 / 5) = a

def targets2 (f : Query → Option (ℕ × ℕ)) : Targets h2_2752 :=
  liftTargets f test2 (0,0) (fun a => by
    unfold test2
    convert card_target2_le a.1 a.2 using 1 <;> congr! 4 <;> exact Subsingleton.elim _ _)

def targets3 (f : Query → Option ℕ) : Targets h3_2752 :=
  liftTargets f test3 0 (fun a => by
    unfold test3
    convert card_target3_le a using 1 <;> congr! 4 <;> exact Subsingleton.elim _ _)

theorem installedTerminal {sz : Sizes} {K V : Type} (rule : PacketRule)
    (G : ReaderGateP sz K V) (t : Raw sz Bool) (x : K × Coord → Label)
    (T : Query → BitVec 256) (d : Tp N) (i : Fin N) {q : Query} {a : α}
    (hit : (installedSchedule rule G t x N).ask i (words N d) = some q)
    (addr : spec q = some a) :
    (installedSchedule rule G t x N).Terminal (liftTargets spec test base small) i (words N d) ↔
      test a (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk T d q) := by
  unfold Schedule.Terminal
  rw [hit, ← installedAnswer rule G t x T d i hit]
  exact mem_lift spec test base small addr _

#print axioms liftTargets
#print axioms mem_lift
#print axioms targets2
#print axioms targets3
#print axioms installedTerminal
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
