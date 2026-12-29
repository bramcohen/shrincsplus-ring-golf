import Uniform2752ReaderKeySlice

/-! Extend each local completion with one index for each possible
branch. The product has constant size across selections. Reading the
selected coordinate realizes the requested conditional law exactly. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {I J T Y A : Type} [Fintype T] [DecidableEq T] {B : T → Type}
    (L : I × J → Type) (which : ∀ i j, L (i,j) → T)
    {p : ∀ t, ProbComp (B t)} (r : ∀ t, Replica (p t))

abbrev Augmented (z : I × J) := L z × (∀ t, (r t).I)

def augment (mk : ∀ t, B t → Y) (i : I) (j : J) (c : Augmented L r (i,j)) : Y :=
  let t := which i j c.1
  mk t ((r t).out (c.2 t))

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

omit [Nonempty I] [Fintype J] [Nonempty J] [∀ i, Nonempty (L i)] in
theorem augment_places (x : ∀ i j, L (i,j) → A) {q : ProbComp A} (law : Places L x q) :
    Places (Augmented L r) (fun i j c => x i j c.1) q := by
  intro j f nn
  rw [law j f nn]
  refine congrArg (fun u : ℚ => ENNReal.ofReal (u : ℝ)) ?_
  exact umean_congr fun i => (umean_prod_fst (B := ∀ t, (r t).I)
    (fun c => f (x i j c))).symm

theorem augment_event [DecidableEq Y] (mk : ∀ t, B t → Y) (y : Y)
    (t : T)
    (unique : ∀ u a, mk u a = y → u = t) :
    Pr[= y | jointSample (Augmented L r) (augment L which r mk)] =
      Pr[= t | jointSample L which] * expectedValue (p t) (fun a =>
        ENNReal.ofReal (((if mk t a = y then 1 else 0) : ℚ) : ℝ)) := by
  let f := fun a : B t => if mk t a = y then (1 : ℚ) else 0
  let m := umean (r t).I (fun i => f ((r t).out i))
  have atom : expectedValue (p t) (fun a => ENNReal.ofReal (f a : ℝ)) = ENNReal.ofReal (m : ℝ) := by
    exact (r t).mean f (fun _ => by unfold f; split <;> simp)
  have nn : 0 ≤ umean J (fun j => massAt L which j t) :=
    umean_nonneg fun _ => umean_nonneg fun _ => umean_nonneg fun _ => by split <;> simp
  rw [joint_atom_law, joint_atom_law, atom,
    ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr nn), ← Rat.cast_mul]
  refine congrArg (fun u : ℚ => ENNReal.ofReal (u : ℝ)) ?_
  rw [← umean_mul_right]
  refine umean_congr fun j => ?_
  unfold massAt
  rw [← umean_mul_right]
  refine umean_congr fun i => ?_
  rw [umean_prod, ← umean_mul_right]
  refine umean_congr fun c => ?_
  have step (u : T) :
      umean (∀ k, (r k).I) (fun d => if mk u ((r u).out (d u)) = y then 1 else 0) =
        (if u = t then 1 else 0) * m := by
    by_cases h : u = t
    · subst u
      rw [if_pos rfl, one_mul]
      let e := Equiv.piSplitAt t (fun k => (r k).I)
      refine Eq.trans ?_ ((umean_equiv e (fun d => f ((r t).out d.1))).trans
        (umean_prod_fst (fun x => f ((r t).out x))))
      rfl
    · have miss : ∀ a, mk u a ≠ y := fun a he => h (unique u a he)
      simp [miss,h,umean]
  exact step (which i j c)

theorem augment_atom [DecidableEq Y] (mk : ∀ t, B t → Y) (y : Y)
    (t : T) [DecidableEq (B t)] (v : B t)
    (unique : ∀ u a, mk u a = y → u = t)
    (localHit : ∀ a, mk t a = y ↔ a = v) :
    Pr[= y | jointSample (Augmented L r) (augment L which r mk)] =
      Pr[= t | jointSample L which] * Pr[= v | p t] := by
  rw [augment_event L which r mk y t unique, ← atom_mean (p t) v]
  simp only [localHit]

end
end Uniform2752.Machine.Completion
