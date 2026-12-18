import Uniform2754TransportRebaseRun
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550

def Earlier (k : Cell) : Prop := ∀ b i, quarterCell b i ≠ k

def External {A : Type} (f : Table → A) : Prop :=
  ∀ T U, (∀ k, Earlier k → T k = U k) → f T = f U

theorem earlier_byte {k : Cell} (h : k.val % 256 ≠ 231) : Earlier k := by
  intro b i e
  subst k
  apply h
  simp only [quarterCell,Wire.Ring.packet]
  omega

theorem earlier_row {k : Cell} (h : 2 ≤ (k.val / 2^90) % 64) : Earlier k := by
  intro b i e
  subst k
  simp only [quarterCell,Wire.Ring.packet,Wire.Ring.serial,Wire.quarter] at h
  change 2 ≤ ((231 + i.1.val * 2^8 + ((7+1) * 2^8 + i.2.1.val * 2^14 +
    1 * 2^26 + i.2.2.val * 2^32) * 2^64 +
    (encode (b i.1 i.2.1 true)).val * 2^254 +
    (encode (b i.1 i.2.1 false)).val * 2^383) / 2^90) % 64 at h
  omega

theorem preserved {A : Type} {f : Table → A} (hf : External f) (b c : Base) (T : Table) :
    f (changeBase b c T) = f T := by
  apply hf
  intro k hk
  exact congrArg T (switch_other b c hk)

variable (f g : Table → Base) (hf : External f) (hg : External g)

include hf hg in
theorem double : Function.Involutive (fun T => changeBase (f T) (g T) T) := by
  intro T
  dsimp only
  rw [preserved hf,preserved hg]
  exact (changeBase (f T) (g T)).left_inv T

def exchange (hf : External f) (hg : External g) : Table ≃ Table :=
  (double f g hf hg).toPerm

variable {K A : Type} [DecidableEq K] (w : Layout K)
include hf hg in
theorem exchange_run (T : Table) (d : Driver K A) (n : ℕ) (cur : Cursor K A) :
    w.drive (g (exchange f g hf hg T)) (exchange f g hf hg T) d n cur =
      w.drive (f T) T d n cur := by
  change w.drive (g (changeBase (f T) (g T) T)) (changeBase (f T) (g T) T) d n cur = _
  rw [preserved hg]
  exact w.rebase_drive _ _ _ _ _ _

#print axioms exchange_run
#print axioms earlier_row
end
end Uniform2754.Menu.Transport.QueueSite.Layout
