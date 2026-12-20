import Uniform2754LatePrefixModeBudget
import Uniform2754LatePrefixModes

/-! The target chooses a bit every time. Pending helpers supply two
additional bits on precisely those dates where a pair is due. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open PairPrice

structure Draw where
  c : Bool
  d : Bool
  e : Bool

def draws (pending : Bool) : List Draw :=
  if pending then [false,true].flatMap fun c => [false,true].flatMap fun d =>
    [false,true].map (Draw.mk c d)
  else [⟨false,false,false⟩,⟨true,false,false⟩]

def Draw.mode (pending a : Bool) (b : Draw) :=
  if pending then pairMode a b.c b.d else 0

def Draw.charge (pending discount a : Bool) (b : Draw) :=
  if pending then PairPrice.charge discount a b.c b.d b.e else 1

def Draw.weight (pending discount a : Bool) (b : Draw) : ℚ :=
  (b.charge pending discount a : ℚ) / (if pending then 8 else 2)

theorem draw_mem (pending : Bool) (b : Draw)
    (off : pending = false → b.d = false ∧ b.e = false) : b ∈ draws pending := by
  obtain ⟨c,d,e⟩ := b
  cases pending
  · obtain ⟨rfl,rfl⟩ : d = false ∧ e = false := off rfl
    cases c <;> simp [draws]
  · simp only [draws,if_true]
    refine List.mem_flatMap.mpr ⟨c,by cases c <;> simp,?_⟩
    refine List.mem_flatMap.mpr ⟨d,by cases d <;> simp,?_⟩
    exact List.mem_map.mpr ⟨e,by cases e <;> simp,rfl⟩

theorem draw_weight (pending discount a : Bool) (b : Draw) :
    0 ≤ b.weight pending discount a := by
  unfold Draw.weight
  split <;> positivity

theorem draw_sum (pending discount a : Bool) (f : ℕ → ℚ) :
    ((draws pending).map fun b => b.weight pending discount a * f (b.mode pending a)).sum =
      ((List.range (if pending then 3 else 1)).map fun m =>
        (modeWeight pending discount m : ℚ)/4 * f m).sum := by
  cases pending
  · norm_num [draws,Draw.weight,Draw.mode,Draw.charge,modeWeight,
      show List.range 1 = [0] by decide]
    <;> ring
  · rw [show (if true then 3 else 1 : ℕ) = 3 from rfl,←pair_average a]
    simp only [draws,if_true,sum_bind,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Draw.weight,Draw.mode,Draw.charge,sumBits,add_div,div_mul_eq_mul_div]

#print axioms draw_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
