import RootEarlyBind
namespace Short2755.Primary.RootGame.FitsCert
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Distinct
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
theorem one (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
  (j : J) (f : D j → ℚ) :
  umean (∀ i, D i) (fun H => f (H j)) = umean (D j) f := by
 exact (umean_equiv (Equiv.piSplitAt j D) (fun p => f p.1)).trans (umean_prod_fst f)
theorem two (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
  (j l : J) (h : j ≠ l) (f : D j → ℚ) (g : D l → ℚ) :
  umean (∀ i, D i) (fun H => f (H j)*g (H l)) = umean (D j) f * umean (D l) g := by
 let m : {i // i ≠ j} := ⟨l,h.symm⟩
 refine (umean_equiv (Equiv.piSplitAt j D) (fun p => f p.1 * g (p.2 m))).trans ?_
 refine (umean_prod_mul f (fun y : ((i : {i // i ≠ j}) → D i) => g (y m))).trans ?_
 exact congrArg _ (one (fun i : {i // i ≠ j} => D i.val) m g)
def code (n : ℕ) : Fin 29 := if h : n ≤ 28 then ⟨n,by omega⟩ else 0
abbrev Hist (n : Fin 29) := Fin n.val → Choice
abbrev Site := Σ n : Fin 29, Hist n
abbrev Sample (J : Type) := J → Site
abbrev Body (c : J → ℕ) := (j : J) → Hist (code (c j))
def record (c : J → ℕ) (H : Body c) : Sample J := fun j => ⟨code (c j),H j⟩
def value (t : Fin 3) (a : Site) : ℚ :=
 if 0 < a.1.val then RootPrice.amount t a.2 else 0
variable (L : Layout J K)
def score (j : J) (i : K × Sample J) :=
 if j ∈ L.sets i.1 then value (L.cls j) (i.2 j) else 0
end
end Short2755.Primary.RootGame.FitsCert
