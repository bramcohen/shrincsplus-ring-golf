import Alias29Chunk
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF _root_.Alias29.Transform
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
abbrev tuple4 (x y z w : ℕ) : Quad :=
  Fin.cons x (Fin.cons y (Fin.cons z (Fin.cons w (fun _ => 0))))
def amountAt (b : ℕ) (f : ℕ → ℕ) (x y z w : ℕ) :=
  let n := cap b+1
  if x>n ∨ y>n ∨ z>n ∨ w>n then (0:ℤ) else ((canon (cnt b x y z w) f : ℕ) : ℤ)
def δ (f : ℕ → ℤ) (x : ℕ) := canon x f - canon (x+1) f
def quickDiff (b : ℕ) (f : ℕ → ℕ) (x y z w : ℕ) :=
  δ (fun a => δ (fun c => δ (fun d => δ (amountAt b f a c d) w) z) y) x

theorem amountEq (b : ℕ) (f : ℕ → ℕ) (m : Quad) :
    amountAt b f (m 0) (m 1) (m 2) (m 3) =
    if ∀ i, m i ≤ cap b+1 then (f (countAt (packed b) m):ℤ) else 0 := by
  simp only [amountAt,canon_eq]
  have eq : (∀ i, m i ≤ cap b+1) ↔
      ¬(m 0 > cap b+1 ∨ m 1 > cap b+1 ∨ m 2 > cap b+1 ∨ m 3 > cap b+1) := by
    simp [Fin.forall_fin_succ]
  by_cases h : ∀ i, m i ≤ cap b+1
  · rw [if_pos h,if_neg (eq.mp h),cnt_eq b m h]
  · rw [if_neg h,if_pos (not_not.mp (mt eq.mpr h))]

theorem quickEq (b : ℕ) (f : ℕ → ℕ) (x y z w : ℕ) :
    quickDiff b f x y z w =
    _root_.Alias29.Transform.diff 4 (cap b+1) (fun t => f (countAt (packed b) t)) (tuple4 x y z w) := by
  let t := tuple4 x y z w
  have a (s : Fin 4 → Fin 2) := amountEq b f (fun i => t i + (s i).val)
  unfold _root_.Alias29.Transform.diff
  change _ = sweep 4 (fun s => if ∀ i, t i + (s i).val ≤ cap b+1 then
    (f (countAt (packed b) (fun i => t i+(s i).val)):ℤ) else 0)
  simp_rw [← a]
  simp only [quickDiff,δ,canon_eq,sweep]
  rfl
#print axioms quickEq
end Short2755.Primary.RootGame.Alias29.Paths
