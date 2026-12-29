import Uniform2752InteriorBandFlag

/-! Nonnegativity of the exact rational flag vectors. Lookup
falls back to a nonnegative vector if a flag is absent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section

def pair (p : ℚ × ℚ) := 0 ≤ p.1 ∧ 0 ≤ p.2
def vec (v : QVec) := ∀ c, pair (qat v c)
def flags (V : QFlags) := ∀ p ∈ V, vec p.2
def pending (Z : QChanges) := ∀ p ∈ Z, flags p.2

theorem empty : vec [] := by simp [vec,pair,qat,List.getD]

theorem lookup {V : QFlags} (ok : flags V) (f : ℕ) {v : QVec} (base : vec v) :
    vec ((qlookup V f).getD v) := by
  rw [qlookup]
  cases e : V.find? (fun p => p.1 == f) with
  | none => exact base
  | some p => exact ok p (List.mem_of_find?_eq_some e)

theorem kids {V : QFlags} (ok : flags V) (f : ℕ) :
    vec (children V f).1 ∧ vec (children V f).2 :=
  ⟨lookup ok _ empty,lookup ok _ (lookup ok _ empty)⟩

theorem sum {x y : ℚ × ℚ} (a : pair x) (b : pair y) : pair (addPair x y) :=
  ⟨add_nonneg a.1 b.1,add_nonneg a.2 b.2⟩

theorem row {L R : QVec} (l : vec L) (r : vec R) (es : List Entry) : pair (qadvRow L R es) := by
  induction es with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e es ih =>
    rw [adv_cons]
    apply sum _ ih
    obtain ⟨a,b⟩ := l e.h
    obtain ⟨c,d⟩ := r e.h
    simp only [pair,contribution]
    constructor <;> positivity

theorem advance {V : QFlags} (ok : flags V) (op : Op) (f : ℕ) : vec (qadvance op V f) := by
  intro c
  rw [advance_at]
  exact row (kids ok f).1 (kids ok f).2 _

theorem scale {v : QVec} (ok : vec v) (den : ℕ) : vec (qscale den v) := by
  intro c
  constructor
  · change 0 ≤ component false (qat (qscale den v) c)
    rw [scale_at]
    exact div_nonneg (ok c).1 (Nat.cast_nonneg _)
  change 0 ≤ component true (qat (qscale den v) c)
  rw [scale_at]
  exact div_nonneg (ok c).2 (Nat.cast_nonneg _)

#print axioms advance
#print axioms scale
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
