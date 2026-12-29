import ReaderCompletedMaps2752

/-! ReaderCompletion2752, the placement law from a split of the uniform table.

The base draw draws a raw table, then a uniform table on a finite set `X`, then an independent tape.
For each pair `j` let `ψ j : X ≃ K × C' j` split the table into a common exterior part `K` and the
cells that depend on the key at `j` (`C' j`; for instance the words at the key's install requests
and genuine cells, which the key overwrites or reads). Then

* `replica_bind_uniform`: the draw has the structured replica `I₀ × X × W` with `I₀`, `W` replicas
  of the raw table and tape draws;
* `places_of_equiv`: a replica `R` of any draw with, for each `j`, an equivalence
  `R.I ≃ E × C' j` gives `Places` with exterior `E` and completion `C' j`;
* `places_split`: hence the base draw `Places` with exterior `I₀ × K × W`, completion `C' j` and
  `x e j c = (raw, (ψ j).symm (k, c), tape)`.

The completion at `j` may differ from pair to pair; the exterior does not depend on `j`. Whether the
mask reads only the exterior (`stable`) is the physical input of ReaderGuards §2 and is not used
here. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

/-- A replica of a draw, split per pair into a fixed exterior and a pair-dependent completion,
gives the single-pair placement law. -/
theorem places_of_equiv {A E J : Type} [Fintype E] [Nonempty E] [DecidableEq E] [Fintype J]
    [DecidableEq J] (C' : J → Type) [∀ j, Fintype (C' j)] [∀ j, Nonempty (C' j)]
    {p : ProbComp A} (R : Replica p) (φ : ∀ j, R.I ≃ E × C' j) :
    Places (fun i : E × J => C' i.2) (fun e j c => R.out ((φ j).symm (e, c))) p := by
  intro j f nn
  rw [R.mean f nn]
  congr 2
  rw [← umean_prod (fun ec : E × C' j => f (R.out ((φ j).symm ec)))]
  exact ((umean_equiv (φ j) (fun ec => f (R.out ((φ j).symm ec)))).symm.trans
    (umean_congr fun i => by rw [Equiv.symm_apply_apply])).symm

/-- The structured replica of a raw draw, a uniform table and an independent tape. -/
def replica_bind_uniform {R W X : Type} [Fintype X] [Nonempty X] (q : ProbComp R) (rq : Replica q)
    (t : ProbComp W) (rt : Replica t) :
    Replica (q >>= fun r => uniform X >>= fun z => t >>= fun w => pure (r, z, w)) where
  I := rq.I × X × rt.I
  out i := (rq.out i.1, i.2.1, rt.out i.2.2)
  mean f nn := by
    let g (r : R) (z : X) : ℚ := umean rt.I (fun w => f (r, z, rt.out w))
    let F (r : R) : ℚ := umean X (g r)
    have gnn : ∀ r z, 0 ≤ g r z := fun r z => umean_nonneg fun _ => nn _
    have Fnn : ∀ r, 0 ≤ F r := fun r => umean_nonneg fun z => gnn r z
    have inner (r : R) (z : X) :
        expectedValue (t >>= fun w => pure (r, z, w)) (fun x => ENNReal.ofReal (f x : ℝ)) =
          ENNReal.ofReal (g r z : ℝ) := by
      rw [expectedValue_bind]
      simp only [expectedValue_pure]
      exact rt.mean (fun w => f (r, z, w)) fun _ => nn _
    have mid (r : R) :
        expectedValue (uniform X >>= fun z => t >>= fun w => pure (r, z, w))
          (fun x => ENNReal.ofReal (f x : ℝ)) = ENNReal.ofReal (F r : ℝ) := by
      rw [expectedValue_bind]
      simp only [inner]
      exact uniformMean (g r) (gnn r)
    rw [expectedValue_bind]
    simp only [mid]
    rw [rq.mean F Fnn, umean_prod]
    congr 2
    refine umean_congr fun i => ?_
    rw [umean_prod]

/-- The single-pair placement law for a raw draw, a uniform table split per pair, and a tape. -/
theorem places_split {R W X K J : Type} [Fintype X] [Nonempty X] [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype J] [DecidableEq J] (C' : J → Type) [∀ j, Fintype (C' j)]
    [∀ j, Nonempty (C' j)] (ψ : ∀ j, X ≃ K × C' j)
    (q : ProbComp R) (rq : Replica q) (t : ProbComp W) (rt : Replica t) [DecidableEq rq.I]
    [DecidableEq rt.I] :
    Places (fun i : (rq.I × K × rt.I) × J => C' i.2)
      (fun e j c => (rq.out e.1, (ψ j).symm (e.2.1, c), rt.out e.2.2))
      (q >>= fun r => uniform X >>= fun z => t >>= fun w => pure (r, z, w)) := by
  let Rp := replica_bind_uniform q rq t rt (X := X)
  let φ (j : J) : Rp.I ≃ (rq.I × K × rt.I) × C' j :=
    { toFun := fun i => ((i.1, ((ψ j) i.2.1).1, i.2.2), ((ψ j) i.2.1).2)
      invFun := fun ec => (ec.1.1, (ψ j).symm (ec.1.2.1, ec.2), ec.1.2.2)
      left_inv := fun i => by
        rcases i with ⟨a, b, c⟩
        show (a, (ψ j).symm (((ψ j) b).1, ((ψ j) b).2), c) = (a, b, c)
        rw [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun ec => by
        rcases ec with ⟨⟨a, b, c⟩, d⟩
        show ((a, ((ψ j) ((ψ j).symm (b, d))).1, c), ((ψ j) ((ψ j).symm (b, d))).2) = ((a, b, c), d)
        rw [Equiv.apply_symm_apply] }
  have h := places_of_equiv C' Rp φ
  intro j f nn
  rw [h j f nn]
  rfl

#print axioms places_of_equiv
#print axioms places_split
end
end Uniform2752.Machine.Completion
