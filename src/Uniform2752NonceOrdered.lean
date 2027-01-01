import Uniform2752NonceCatalog

/-! Use the PM coordinates before imposing first equality. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM (Nonces)
open MenuRisk (Width)

variable {Z T : Type} [Fintype Z] [DecidableEq T] {p : P}
    (c : Catalog Z T) (z : Z)

def Comparison.inputAt (d : Comparison Z T) (b : Bool) : Word → Fin d.n :=
  (d.path b).input z (d.entry b)

def Comparison.hit (d : Comparison Z T) (a b : Word) :=
  let x := d.inputAt z false a
  let y := d.inputAt z true b
  x ≠ y ∧ rowMap (d.read z) x = rowMap (d.read z) y

def Witness (t : (width p).Test) (E : Tuple p → Prop) : Prop :=
  ∃ i j : Nonces p, i ≠ j ∧
    ((∀ v, E v → project (v i) = project (v j)) ∨
      ∀ v : Tuple p, ∃ (r s : Alphabet) (d : Comparison Z T),
        c ⟨p,t,r,s⟩ = some d ∧ ∀ a b, E (put i j v a b) → d.hit z a b)

theorem hitPrice (d : Comparison Z T) (ok : ¬ d.fail z) :
    (∑ a : Word, ∑ b : Word, cost (d.hit z a b)) ≤
      Fintype.card Word * (Fintype.card Word * fee) := by
  let g := rowMap (d.read z)
  let f := fun i j => cost (i ≠ j ∧ g i = g j)
  change (∑ a : Word, ∑ b : Word, f (d.inputAt z false a) (d.inputAt z true b)) ≤ _
  rw [pairSum (d.inputAt z false) (d.inputAt z true) f]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  have h : offDiag (law (d.inputAt z false)) (law (d.inputAt z true)) g ≤ fee :=
    le_of_not_gt ok
  simpa [offDiag,f,cost,mul_ite] using h

theorem witnessPrice (ok : ¬ bad c z) (t : (width p).Test) (E : Tuple p → Prop)
    (h : Witness c z t E) :
    (∑ v, ind (E v)) ≤ Fintype.card (Tuple p) * Short2755.Windows.floorQ := by
  refine firstComparison E fee ?_ le_rfl
  obtain ⟨i,j,ne,nonce | mapped⟩ := h
  · refine (noncePrice i j ne E nonce).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    norm_num [fee]
  · apply fresh i j ne
    intro v
    obtain ⟨r,s,d,assigned,charge⟩ := mapped v
    have low : ¬ d.fail z := fun e => ok ⟨⟨p,t,r,s⟩,d,assigned,e⟩
    refine le_trans ?_ (hitPrice z d low)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    unfold cost
    by_cases yes : E (put i j v a b)
    · rw [if_pos yes,if_pos (charge a b yes)]
    · rw [if_neg yes]; split <;> norm_num

abbrev Lists (p : P) := Tuple p → Width.Labels (width p) Alphabet

def firstAt (l : Lists p) (t : (width p).Test) (v : Tuple p) :=
  Width.equal (l v) t ∧ ¬ Width.same (l v) t

def repeatsAt (l : Lists p) (v : Tuple p) := ∃ t, Width.equal (l v) t

theorem orderedBound (ok : ¬ bad c z) (l : Lists p)
    (w : ∀ t, Witness c z t (firstAt l t)) :
    (∑ v, ind (repeatsAt l v)) ≤
      Fintype.card (Tuple p) * (119808 * Short2755.Windows.floorQ : ℚ) := by
  refine goodMap (repeatsAt l) (firstAt l) ?_ ?_ (fun t => witnessPrice c z ok t _ (w t))
  · rw [Width.tests]
    exact (width p).budget_le
  · intro v e
    exact MenuRisk.earliest (Width.equal (l v)) (Width.same (l v)) (Width.prior (l v)) e

#print axioms hitPrice
#print axioms witnessPrice
#print axioms orderedBound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
