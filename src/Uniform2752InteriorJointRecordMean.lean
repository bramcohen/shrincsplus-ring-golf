import Uniform2752InteriorJointPhysicalWords

/-! JointPhysicalWords2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {k : Fin 3} {q : ℕ} (I : Finset (Fin q)) (R : Core k)
variable {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
  (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)

theorem recordMean (g : Draw q) (a : ℚ) (pos : 0 ≤ a)
    {T : Fin 11 → Type} [∀ i, Fintype (T i)]
    (label : ∀ i, T i → Fin q) (inj : ∀ i, Function.Injective (label i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i t v, 0 ≤ test i t v)
    (hit : ∀ x r, g x r ≠ 0 → g x r ≤ a ∧ centersAt k x r 0 = I ∧ (draw k r).1 = R ∧
      (∀ i, W i (Event.owner k (x (D.label i)))
        (read (Event.path k (x (D.label i))) (D.start i) (D.len i))) ∧
      ∀ i, test i ((splitRanks r.2).1 i) (fun u => (splitRanks (x (label i u)).2).1 i) = 1) :
    startMean k I g ≤ wordConstant I R D W a / ((16*2^k.val : ℚ)*2^44) *
      (∏ l, firstFactor I R (wordFactor D W) l) *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  have off (x r) (miss : centersAt k x r 0 ≠ I) : g x r = 0 := by
    by_contra ne
    exact miss (hit x r ne).2.1
  refine wordMean I R D W g off a (fun _ => label) (fun _ => inj) test nn ?_
  intro o v t
  let y := (splitAll k q).symm (o,v,t)
  have eq : splitAll k q y = (o,v,t) := (splitAll k q).apply_symm_apply _
  change g y.1 y.2 ≤ (∏ i, test i (t i) (fun u => v (label i u) i)) * wordRest I R D W a o
  by_cases ne : g y.1 y.2 = 0
  · rw [ne]
    exact mul_nonneg (prod_nonneg fun i _ => nn _ _ _) (by unfold wordRest; split <;> simp [pos])
  obtain ⟨le,init,target,words,digits⟩ := hit y.1 y.2 ne
  have good : passesWords I R D W o := by
    rw [← show (splitAll k q y).1 = o from congrArg Prod.fst eq]
    exact actualPass I R D W y.1 y.2 init target words
  have one (i : Fin 11) : test i (t i) (fun u => v (label i u) i) = 1 := by
    have h : test i ((splitAll k q y).2.2 i)
        (fun u => (splitAll k q y).2.1 (label i u) i) = 1 := digits i
    rw [eq] at h
    exact h
  rw [prod_eq_one (fun i _ => one i),one_mul,wordRest,if_pos good]
  exact le

#print axioms recordMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
