import Uniform2754HighSourceRollingBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2700000

def lane (e : Bool) (w : Block) (p z : Census) :=
  ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
    reuse p.b p.c p.d j l * advance e w p z j l

theorem expand (e : Bool) (w : Block) (p z : Census) :
    lane e w p z =
    ∑ j ∈ range (p.b+1),∑ r ∈ range (p.c+1),∑ s ∈ range (p.d+1),
      weight p.b p.c p.d j r s * advance e w p z j (r+s) :=
  sum_congr rfl fun j _ => merged p.b p.c p.d j (advance e w p z j)

theorem laneNN (e : Bool) {w : Block} (v : w.valid) (p z : Census) :
    0≤lane e w p z := by
  exact sum_nonneg fun j _ => sum_nonneg fun l _ =>
    mul_nonneg (positive _ _ _ _ _) (advanceNN e v _ _ _ _)

theorem active (e : Bool) {w : Block} (v : w.valid) {p z : Census} (h : lane e w p z ≠ 0) :
    p.load≤z.load := by
  by_contra a
  apply h
  unfold lane
  refine sum_eq_zero (fun j _ => sum_eq_zero (fun l _ => ?_))
  have u : ¬(admissible w p j l ∧ changed e w p j l=z) := by
    rintro ⟨m,rfl⟩
    apply a
    rw [conservation v m]
    omega
  rw [advance,if_neg u,mul_zero]

structure Step where
  last : Bool
  source : Finset Census
  menu : Census → List Block
  valid : ∀ p ∈ source,∀ w ∈ menu p,w.valid

def entry (S : Step) (p z : Census) := ((S.menu p).map fun w => lane S.last w p z).sum
def roll (S : Step) (T : Table) : Table :=
  fun z => ∑ p ∈ S.source,T p * entry S p z

theorem entryNN (S : Step) {p : Census} (h : p ∈ S.source) (z : Census) :
    0≤entry S p z := by
  apply List.sum_nonneg
  intro x m
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp m
  exact laneNN _ (S.valid p h w l) p z

theorem entryZero (S : Step) {p : Census} (h : p ∈ S.source) (z : Census) (lt : z.load<p.load) :
    entry S p z=0 := by
  have eq (w : Block) (m : w ∈ S.menu p) : lane S.last w p z=0 := by
    by_contra a
    exact (not_le.mpr lt) (active S.last (S.valid p h w m) a)
  have u : ((S.menu p).map fun w => lane S.last w p z) = (S.menu p).map (fun _ => (0:ℚ)) :=
    List.map_congr_left eq
  simp [entry,u]

theorem rollMono (S : Step) {T U : Table} (z : Census)
    (le : ∀ p ∈ S.source,p.load≤z.load → T p ≤ U p) :
    roll S T z ≤ roll S U z := by
  apply sum_le_sum
  intro p m
  by_cases a : p.load≤z.load
  · exact mul_le_mul_of_nonneg_right (le p m a) (entryNN S m z)
  simp only [entryZero S m z (by omega),mul_zero,le_refl]
#print axioms rollMono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
