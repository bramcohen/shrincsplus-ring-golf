import VerificationFoldOrder
import VerificationChainCounts

/-! §3.4. Apply the selector at every live round of a decoded vector.
The caller supplies the machine paths of the ordinary prefix and the
absorbing suffix. Charge them separately so the cost of choosing a
pair applies only to rounds of the last nine digits. -/

namespace Alias29.U2752.VerifyChains.Fold
open ShrincsGolf.Riscv VerifyStages
open Uniform2752.CountScreen (layer newNX unrank unrank_ok)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

/-- All potential slots fit. Only actual rounds need counter and order
proofs. In particular a zero digit has no round. -/
structure Schedule (r : Row) (d : r.Word) (i : Fin 9) : Prop where
  fits : ∀ k, r.schedule i k < 10
  active : let c := Fin.natAdd r.plain i
           ∀ j : Fin (d c), Round r i (r.start d c + j.val) (d c - (j.val+1))

variable {l : Fin 4} {rank : Nat}

/-- The verifier accepts the full rank interval as input to this
calculation. No signing screen or coverage condition is needed. -/
theorem decoded (hr : rank < newNX l.val) (i : Fin 9) :
    let r := layer l.val
    Schedule r (unrank r rank) i := by
  let r := layer l.val
  let d := unrank r rank
  have width : r.widths (Fin.natAdd r.plain i) = r.width := by
    rw [Row.widths, Fin.append_right]; rfl
  have ok : d (Fin.natAdd r.plain i) < r.width := by
    rw [← width]
    exact (unrank_ok l.isLt hr).1 _
  refine ⟨fun k => (prior l i k).ten, ?_⟩
  intro c j
  change Round r i (r.widths (Fin.natAdd r.plain i) - 1 - d c + j.val) (d c - (j.val+1))
  rw [width]
  exact round l i ok j

def fees (r : Row) (d : r.Word) (a b : Charges) : Fin (r.plain+9) → Nat :=
  Fin.append (fun i => a.enter + a.leave + d (i.castAdd 9) * a.step)
    (fun i => b.enter + b.leave + d (Fin.natAdd r.plain i) * b.step)

theorem split_fees (r : Row) (d : r.Word) (a b : Charges) :
    (∑ k, fees r d a b k) =
      a.total r.plain (∑ i : Fin r.plain, d (i.castAdd 9)) +
      b.total 9 (∑ i : Fin 9, d (Fin.natAdd r.plain i)) := by
  rw [Fin.sum_univ_add]
  simp only [fees, Fin.append_left, Fin.append_right, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, ← Finset.sum_mul, Charges.total, Nat.mul_add]

variable {im : Image} {a b : Charges} {boundary : Nat → Boundary}

/-- Each chain runs between successive boundaries of the same vector.
The absorbing caller may use the slot, pointer and template facts in
`Schedule.active` to justify its selection and code premises. -/
structure Paths (im : Image) (r : Row) (d : r.Word) (a b : Charges)
    (boundary : Nat → Boundary) where
  plain : ∀ i : Fin r.plain, let k := i.castAdd 9
    Chain im a (r.start d k) (d k) (boundary k.val) (boundary (k.val+1))
  folded : ∀ i : Fin 9, Schedule r d i → let k := Fin.natAdd r.plain i
    Chain im b (r.start d k) (d k) (boundary k.val) (boundary (k.val+1))

abbrev DecodedPaths (im : Image) (l : Fin 4) (rank : Nat) (a b : Charges)
    (boundary : Nat → Boundary) :=
  Paths im (layer l.val) (unrank (layer l.val) rank) a b boundary

def stage (hr : rank < newNX l.val) (paths : DecodedPaths im l rank a b boundary) :
    Stage im (boundary 0) (boundary ((layer l.val).plain + 9)) (VerifyPlan.candidate.digits l) := by
  let r := layer l.val
  let d := unrank r rank
  refine Stage.chains (p := VerifyPlan.candidate) (i := l) d
    ((unrank_ok l.isLt hr).2.1.trans (totals l)) le_rfl
    (sequence boundary d (fees r d a b) ?_)
  intro k
  induction k using Fin.addCases with
  | left i =>
    rw [fees, Fin.append_left]
    exact (paths.plain i).run
  | right i =>
    rw [fees, Fin.append_right]
    exact (paths.folded i (decoded hr i)).run

theorem charges (hr : rank < newNX l.val) (paths : DecodedPaths im l rank a b boundary) :
    let r := layer l.val
    let d := unrank r rank
    (stage hr paths).blocks = VerifyPlan.candidate.digits l ∧
    (stage hr paths).ordinary =
      a.total r.plain (∑ i : Fin r.plain, d (i.castAdd 9)) +
      b.total 9 (∑ i : Fin 9, d (Fin.natAdd r.plain i)) :=
  ⟨(unrank_ok l.isLt hr).2.1.trans (totals l), split_fees _ _ _ _⟩

#print axioms decoded
#print axioms split_fees
#print axioms stage
#print axioms charges
end Alias29.U2752.VerifyChains.Fold
