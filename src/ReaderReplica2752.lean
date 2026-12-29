import RootEarlyDraw

/-! ReaderReplica2752.md. Keep a uniform branch index and all child
indices. Only the selected child's coordinate is observed. -/
namespace Uniform2752.Machine
open ShrincsGolfCandidate.CodeW
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open OracleComp OracleSpec OracleComp.EvalDist ProbComp
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

structure Replica {A : Type} (p : ProbComp A) where
  I : Type
  [finite : Fintype I]
  [inhabitedIndex : Nonempty I]
  out : I → A
  mean : ∀ f : A → ℚ, (∀ x, 0 ≤ f x) →
    expectedValue p (fun x => ENNReal.ofReal (f x : ℝ)) =
      ENNReal.ofReal (umean I (fun i => f (out i)) : ℝ)

attribute [instance] Replica.finite Replica.inhabitedIndex

private theorem coordinate_mean {J : Type} [Fintype J] [DecidableEq J]
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] (j : J) (f : D j → ℚ) :
    umean (∀ k, D k) (fun x => f (x j)) = umean (D j) f := by
  exact (umean_equiv (Equiv.piSplitAt j D) (fun p => f p.1)).trans (umean_prod_fst f)

theorem replica_exists {A : Type} (p : ProbComp A) : Nonempty (Replica p) := by
  induction p using ProbComp.inductionOn with
  | pure x =>
    refine ⟨⟨Unit, fun _ => x, ?_⟩⟩
    intro f _
    rw [expectedValue_pure, umean_const]
  | query_bind n mx ih =>
    let r (k) := Classical.choice (ih k)
    let D (k : Fin (n+1)) := (r k).I
    let J := Fin (n+1) × (∀ k, D k)
    refine ⟨⟨J, fun z => (r z.1).out (z.2 z.1), ?_⟩⟩
    intro f hf
    let v (k : Fin (n+1)) := umean (D k) (fun i => f ((r k).out i))
    have nn : ∀ k, 0 ≤ v k := fun k => umean_nonneg fun _ => hf _
    have avg : umean J (fun z => f ((r z.1).out (z.2 z.1))) = umean (Fin (n+1)) v := by
      rw [umean_prod]
      exact umean_congr fun k => coordinate_mean D k (fun i => f ((r k).out i))
    rw [expectedValue_bind, avg, ← uniformMean v nn]
    have step (k : Fin (n+1)) :
        expectedValue (mx k) (fun x => ENNReal.ofReal (f x : ℝ)) =
          ENNReal.ofReal (v k : ℝ) := (r k).mean f hf
    simp only [step]
    apply expectedValue_congr
    intro k
    rw [probOutput_uniformFin, uniform,
      @probOutput_uniformSample (Fin (n+1)) (SampleableType.ofFintype _), Fintype.card_fin]
    push_cast
    rfl

theorem atom_mean {A : Type} [DecidableEq A] (p : ProbComp A) (x : A) :
    expectedValue p (fun y => ENNReal.ofReal (((if y = x then 1 else 0) : ℚ) : ℝ)) =
      Pr[= x | p] := by
  rw [expectedValue_def, tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem Replica.law {A : Type} {p : ProbComp A} (r : Replica p) :
    𝒮[p] = 𝒮[r.out <$> uniform r.I] := by
  let _ : DecidableEq A := Classical.typeDecidableEq A
  apply evalSPMF_ext
  intro x
  let f (y : A) : ℚ := if y = x then 1 else 0
  have nn : ∀ y, 0 ≤ f y := by intro y; unfold f; split <;> simp
  rw [← atom_mean p x, ← atom_mean (r.out <$> uniform r.I) x, expectedValue_map]
  exact (r.mean f nn).trans (uniformMean (fun i => f (r.out i)) (fun _ => nn _)).symm

#print axioms replica_exists
#print axioms atom_mean
#print axioms Replica.law
end
end Uniform2752.Machine
