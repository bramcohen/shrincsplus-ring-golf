import RootFitsPay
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

theorem valueNN (t : Fin 3) (a : Site) : 0 ≤ value t a := by
  unfold value
  split
  · exact umean_nonneg (RootPrice.nn _ _)
  · exact le_rfl

theorem atLoad (g : ℚ → ℚ) (hg : g 0 = 0) (t : Fin 3) (n : ℕ) :
    umean (Hist (code n)) (fun H => g (value t ⟨code n,H⟩)) = pay g t n := by
  have aux (m : Fin 29) : umean (Hist m) (fun H => g (value t ⟨m,H⟩)) = pay g t m.val := by
    have u : m.val ≤ 28 := by omega
    by_cases a : 0 < m.val
    · simp only [value,a,if_true,pay,u,and_self]
    · simp only [value,a,if_false,hg,pay,false_and]
      exact umean_const _ _
  rw [aux]
  by_cases h : n ≤ 28
  · have e : (code n).val = n := by simp [code,h]
    rw [e]
  · have e : (code n).val = 0 := by simp [code,h]
    rw [e]
    simp [pay,h]

variable (L : Layout J K)
def score (j : J) (i : K × Sample J) :=
  if j ∈ L.sets i.1 then value (L.cls j) (i.2 j) else 0

theorem atSite (g : ℚ → ℚ) (hg : g 0 = 0) (k : K) (j : J) (n : ℕ) :
    umean (Hist (code n)) (fun H =>
      g (if j ∈ L.sets k then value (L.cls j) ⟨code n,H⟩ else 0)) =
      masked L.cls L.sets (pay g) k j n := by
  by_cases h : j ∈ L.sets k
  · simpa [h,masked] using atLoad g hg (L.cls j) n
  · simp [h,hg,masked,umean_const]

theorem oneSite (g : ℚ → ℚ) (hg : g 0 = 0) (k : K) (j : J) (c : J → ℕ) :
    umean (Body c) (fun H => g (score L j (k,record c H))) =
      masked L.cls L.sets (pay g) k j (c j) := by
  refine (one (fun i => Hist (code (c i))) j (fun H =>
    g (if j ∈ L.sets k then value (L.cls j) ⟨code (c j),H⟩ else 0))).trans ?_
  exact atSite L g hg k j (c j)

theorem twoSites (g : ℚ → ℚ) (hg : g 0 = 0) (k : K) (j l : J) (h : j ≠ l) (c : J → ℕ) :
    umean (Body c) (fun H => g (score L j (k,record c H)) * g (score L l (k,record c H))) =
      masked L.cls L.sets (pay g) k j (c j)*masked L.cls L.sets (pay g) k l (c l) := by
  refine (two (fun i => Hist (code (c i))) j l h
    (fun H => g (if j ∈ L.sets k then value (L.cls j) ⟨code (c j),H⟩ else 0))
    (fun H => g (if l ∈ L.sets k then value (L.cls l) ⟨code (c l),H⟩ else 0))).trans ?_
  rw [atSite L g hg,atSite L g hg]
#print axioms twoSites
end
end Short2755.Primary.RootGame.FitsCert
