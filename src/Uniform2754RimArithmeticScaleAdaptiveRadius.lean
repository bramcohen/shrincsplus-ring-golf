import Uniform2754RimArithmeticScaleAdaptivePlain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 1400000

/-- Cost order charged by an ascending endpoint of the early block. -/
def loss (v : Cut) := if v.1 = 0 then min v.2 2 else if v.2 ≤ 2 then 3 else 4

def active (v : Cut) :=
  decide (v.1 ≤ v.2 ∧ v.2 ≤ 3 ∧ (v.1 = v.2 → v.1 ≤ 1))

def charged (L : Hist (Cut × ℕ)) : Bool :=
  (grouped L).all fun t => active t.1 &&
    (List.range (loss t.1)).all fun r => decide (costMoment 179 t.2 r = 0)

def needs (n : ℕ) (T U : Moments) := ∀ a b, a ≤ b → Cap.Active (a,b) →
  ∀ i j, i+j+loss (a,b) ≤ n → T (a,b) i j = U (a,b) i j

def run (n A : ℕ) (R : Support) (T : Moments) (c h : ℕ) :=
  (R.map fun z => piece (full n) z.1 c (message z.2 A T) h).sum

private theorem msg (A : ℕ) (L : Hist (Cut × ℕ)) (T : Moments) (i b : ℕ) :
    message L A T i b = merge A T L i b := by
  rw [merge_eq]
  simp only [message,conv,powers,mul_right_comm (_:ℤ) (T _ _ _) _]

theorem message_radius (n : ℕ) (L : Hist (Cut × ℕ)) (T U : Moments)
    (ok : charged L = true) (e : needs n T U) (i b : ℕ) (hi : i+b ≤ n) :
    message L 179 T i b = message L 179 U i b := by
  change message L ((179:ℕ):ℤ) T i b = message L ((179:ℕ):ℤ) U i b
  rw [msg,msg]
  unfold merge
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have h := List.all_eq_true.mp ok t ht
  simp only [Bool.and_eq_true,active,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hc⟩,hm⟩ := h
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  by_cases low : b-j < loss t.1
  · have z : costMoment 179 t.2 (b-j) = 0 :=
      of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr low))
    rw [z,mul_zero,zero_mul,zero_mul]
  · have ht' : Cap.Active t.1 := ⟨⟨ha.trans hb,hb⟩,hc⟩
    have g : T t.1 i j = U t.1 i j :=
      e _ _ ha ht' i j (show i+j+loss t.1 ≤ n by omega)
    rw [g]

theorem run_radius (n : ℕ) (R : Support) (T U : Moments)
    (ok : R.all (fun z => charged z.2) = true)
    (e : needs n T U) (c h : ℕ) (hc : c+h ≤ n) :
    run n 179 R T c h = run n 179 R U c h := by
  unfold run
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  unfold piece
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have h₁ := List.mem_range.mp hf
  apply congrArg ((h.choose f : ℤ) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have h₂ := List.mem_range.mp hi
  exact congrArg ((full n z.1 c f i) * ·)
    (message_radius n z.2 T U (List.all_eq_true.mp ok z hz) e i (h-f) (by omega))

theorem transfer_radius (n : ℕ) (hn : n ≤ 78) (R : Support)
    (cover : Covers [9,8,7,6] (0,0) R)
    (ok : R.all (fun z => charged z.2) = true) (L : Moments)
    (e : needs n (Cap.later n) L) (c h : ℕ) (hc : c+h ≤ n) :
    transfer c h = (run n 179 R L c h : ℚ) / Cap.denominator n h := by
  rw [Cap.transfer_eq n c h hc hn,←run_radius n R _ _ ok e c h hc]
  unfold run
  rw [plain_eq n _ _ _ _ _ cover (Cap.later_swap n hn) c h hc]
  rfl

#print axioms transfer_radius
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
