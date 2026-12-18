import Uniform2754RimArithmeticDefSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

/-- Selection cancels even if the two target directions have different availabilities. -/
theorem slot_open (H : ℕ) (u : Cut) (g : Bool → ℤ) :
    slot H u (fun s _ _ => g s.2.2) = 0 := by
  have e (r : ℕ) (v : ℤ) : tree r 2 (fun _ => v) = 0 := by
    simpa using tree_total r 2 (fun _ => v)
  simp only [slot,directedSlot,e,add_zero]

theorem run_zero (hs : List ℕ) (u : Cut) :
    runSlots hs u (fun _ _ _ => 0) = 0 := by
  induction hs generalizing u with
  | nil => rfl
  | cons H hs ih => simp only [runSlots,ih,slot_zero]

theorem run_add (hs : List ℕ) (u : Cut) (g h : Pattern → Cut → ℕ → ℤ) :
    runSlots hs u (fun p v d => g p v d + h p v d) =
    runSlots hs u g + runSlots hs u h := by
  induction hs generalizing u g h with
  | nil => rfl
  | cons H hs ih =>
    simp only [runSlots]
    rw [← slot_add]
    congr 1
    funext s v d
    exact ih v (fun p w e => g (s::p) w (d+e)) (fun p w e => h (s::p) w (d+e))

theorem run_mul (hs : List ℕ) (u : Cut) (m : ℤ) (g : Pattern → Cut → ℕ → ℤ) :
    runSlots hs u (fun p v d => m * g p v d) =
    m * runSlots hs u g := by
  induction hs generalizing u g with
  | nil => rfl
  | cons H hs ih =>
    simp only [runSlots]
    rw [← slot_mul]
    congr 1
    funext s v d
    exact ih v (fun p w e => g (s::p) w (d+e))

theorem run_sum {α : Type} (hs : List ℕ) (u : Cut) (L : List α)
    (g : α → Pattern → Cut → ℕ → ℤ) :
    runSlots hs u (fun p v d => (L.map fun a => g a p v d).sum) =
    (L.map fun a => runSlots hs u (g a)).sum := by
  induction L with
  | nil => simp [run_zero]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [run_add hs u (g a) (fun p v d => (L.map fun x => g x p v d).sum),ih]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
