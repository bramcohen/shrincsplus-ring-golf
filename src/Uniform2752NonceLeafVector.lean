import Uniform2752NonceFixedLabels
/-! See NonceCount2752.md. -/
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


def vectorAt (p : P) (z : Zeros p) (h : Hash) : Width.Labels (width p) Alphabet :=
  labels p (fun r => h (ringQuery r)) (fun i => h (ringQuery (packets p z i)))

def LeafStable (p : P) (H G : Ring → Word) :=
  ∀ u, u.p = widen (packed p) → (u.row = 0 ∨ u.degree.val < 7) → H u = G u

variable {H G : Ring → Word} {p : P} (same : LeafStable p H G)
include same

theorem leafTrail (r : Fin 2) (s : Fin 256) (i : ℕ) (a : Alphabet) :
    eval H (trail p r s i) a = eval G (trail p r s i) a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e (x : Alphabet) : H (stepPort p r s i x) = G (stepPort p r s i x) :=
      same _ rfl (.inr (show 6-i < 7 by omega))
    change project (H (stepPort p r s i (eval H (trail p r s i) a))) =
      project (G (stepPort p r s i (eval G (trail p r s i) a)))
    rw [ih,e]

theorem leafLabels : labels p H = labels p G := by
  funext v o s d i
  unfold labels
  split
  · rename_i h
    have tip (b : Bool) : endValue o H v h i b = endValue o G v h i b :=
      leafTrail same _ _ _ _
    unfold hValue
    rw [leafTrail same,same (pairRead o H v h i) rfl (.inl rfl)]
    unfold pairRead
    rw [tip,tip]
  · exact leafTrail same _ _ _ _


#print axioms leafTrail
#print axioms leafLabels
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
