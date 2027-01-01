import Uniform2752NonceLimb

/-! Replay a retained fill along its physical ordered trajectory. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

variable (q : Hash) (H : Ring → Word) (f : Fill) (p : P) (r : Fin 2) (s : Fin 256)

def aligned : Prop :=
  ∀ e : ℕ, ∀ he : e < 7, q (f.input q e) =
    H (unary (widen (packed p)) r s ⟨e,he⟩ (f.label q (e+1)))

theorem throughFill (yes : aligned q H f p r s) (a : Word) (init : q (f.input q 7) = a)
    (d : ℕ) (hd : d ≤ 7) :
    f.label q (7-d) = wireLabel (eval H (trail p r s d) (project a)) := by
  induction d with
  | zero =>
    rw [Nat.sub_zero,fillLabel _ _ _ le_rfl,init]
    rfl
  | succ i ih =>
    have lt : 6-i < 7 := by omega
    rw [show 7-(i+1) = 6-i by omega,fillLabel q f _ lt.le,yes _ lt]
    have e : f.label q (6-i+1) = wireLabel (eval H (trail p r s i) (project a)) := by
      rw [show 6-i+1 = 7-i by omega]
      exact ih (by omega)
    rw [e]
    rfl

variable {p : P} (v : Tuple p) (o : Owner p) {t : Fin 6} (i : Rank p t)

theorem quarterReplay (h : 2 ≤ t.val)
    (yes : aligned q H f p 1 (siteIndex p (qs o t h)))
    (init : q (f.input q 7) = v (cell o h i)) (d : Fin 8) :
    f.label q (7-d.val) = wireLabel (labels p H v o t d i) := by
  unfold labels
  rw [dif_neg (Nat.not_lt.mpr h)]
  exact throughFill q H f p _ _ yes _ init _ (by omega)

theorem halfReplay (h : t.val < 2)
    (yes : aligned q H f p 0 (halfSite (hs o t h)))
    (init : q (f.input q 7) = H (pairRead o H v h i)) (d : Fin 8) :
    f.label q (7-d.val) = wireLabel (labels p H v o t d i) := by
  unfold labels
  rw [dif_pos h]
  exact throughFill q H f p _ _ yes _ init _ (by omega)

#print axioms throughFill
#print axioms quarterReplay
#print axioms halfReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
