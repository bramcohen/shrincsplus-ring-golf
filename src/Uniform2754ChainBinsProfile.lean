import Uniform2754ChainBinsRoot
import Uniform2754ChainHistoryEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {v : Word44} {g : H → Paired.Status}

def choices (u b : ℕ) (s : Kind) : List Paired.Choice :=
  (if s = .center then rootRuns else
    Run.dark :: (activeRuns (starts u b) false ++ activeRuns (starts u b) true)).map Paired.Choice.plain

theorem choiceEq (u b : ℕ) (s : Paired.Status) (w : Path) :
    Paired.offers s u b (Paired.flipWord w (4*b)) none = choices u b (kind b s) := by
  have e : s.live = true ↔ kind b s = .center := by
    cases s <;> simp only [kind,ageKind,Paired.Status.live] <;> (try split_ifs) <;> simp
  simp only [Paired.offers,Paired.menu,choices,e]

def tariff (u b : ℕ) (t : Fin 4) (s : Kind) (r : Paired.Choice) :=
  if r.shape = .dark then 1 else Paired.ChainHistory.envelope u b t r.shape.first s * (r.shape.atom 1).copies / 16

def pricing (b : ℕ) (D : H → List Paired.Choice) (s : H → Kind)
    (P : H → Paired.Choice → ℚ) (G : Table H) (i : ℕ) :=
  (∑ k : (j : H) → Fin (D j).length, ∑ z : H → Fin (radix b),
    let r := fun j => (D j).get (k j)
    (∏ j, P j (r j)) * row b (fun j => (r j).run) z i
      (G (fun j => stepKind (s j) (r j)))) /
    (radix b:ℚ)^Fintype.card H

def profile (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H) (i : ℕ) :=
  pricing b (fun j => choices u b (s j)) s (fun j => tariff u b (t j) (s j)) G i

omit [DecidableEq X] in
theorem profilePrice (hu : Width u) {S : H → Finset X} {M : H → ℚ} {w : Path}
    (old : ∀ j, Paired.History p key w (S j) b (M j) (g j))
    {G : Table H} (nz : ∀ s j, 0 ≤ G s j) :
    ∃ t : H → Fin 4, ∀ i, billRow u b w g G i ≤ profile u b (fun j => kind b (g j)) t G i := by
  choose t ht using fun j => envelopeBound hu (old j)
  refine ⟨t,fun i => ?_⟩
  have E : (fun j => Paired.offers (g j) u b (Paired.flipWord w (4*b)) none) =
      (fun j => choices u b (kind b (g j))) := funext fun j => choiceEq .. 
  change pricing b (fun j => Paired.offers (g j) u b (Paired.flipWord w (4*b)) none)
    (fun j => kind b (g j)) (fun j => Paired.ChainHistory.price (g j) u b) G i ≤ _
  rw [E,profile]
  unfold pricing
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => sum_le_sum fun z _ => ?_) (by positivity)
  dsimp only
  refine mul_le_mul_of_nonneg_right (prod_le_prod (fun j _ => pricePos ..)
    (fun j _ => ?_)) (rowPos _ _ _ _ (nz _))
  unfold Paired.ChainHistory.price tariff
  split
  · exact le_rfl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht j _) (Nat.cast_nonneg _)) (by norm_num)

omit [DecidableEq X] in
theorem profileStep (hu : Width u) (p : X → Path) (key : X → Fin u) (v : Word44)
    {F G : Table H} (nz : ∀ s j, 0 ≤ G s j)
    (ok : ∀ s t i, i ≤ 65 → profile u b s t G i ≤ F s i) : Step p key v b F G := by
  intro g S M old _ _ i hi
  obtain ⟨t,e⟩ := profilePrice hu old nz
  exact (e i).trans (ok _ t i hi)

def excluded (d : ℕ) : Run → Prop
  | .initial j => d ≤ j
  | .joins i j => i < d ∧ d ≤ j
  | _ => False

theorem skipEq (d : ℕ) (r : Run) : skip d r = if excluded d r then 0 else 1 := by
  unfold skip
  apply if_congr _ rfl rfl
  cases r <;> simp only [Run.atSlot,excluded] <;> (try split_ifs) <;> simp [Event.central] <;> omega

#print axioms profileStep
#print axioms skipEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
