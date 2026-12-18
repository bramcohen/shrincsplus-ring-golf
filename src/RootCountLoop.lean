import RootOfferScan
namespace Short2755.Primary.RootGame.CountCert.Loop
open Grid.Join.CoverageSplit.RootInput.Offer ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 900000
variable {S D L X A : Type} [Fintype D] [Nonempty D]
  (get : S → D → Option A) (e : A ≃ L × X) (next : S → D → S)

def play (s : S) (f : L → X → ℚ) (n : ℕ) :=
  umean (Fin n → D) (loop get e next (fun _ => f) n s)

def rest (s : S) (f : L → X → ℚ) (n : ℕ) (d : D) :=
  match get s d with
  | some _ => 0
  | none => play get e next (next s d) f n

def now (s : S) (f : L → X → ℚ) (d : D) :=
  match get s d with
  | some a => f (e a).1 (e a).2
  | none => 0

theorem split (s : S) (f : L → X → ℚ) (n : ℕ) :
    play get e next s f (n+1) = umean D (now get e s f) + umean D (rest get e next s f n) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => D)
  unfold play
  rw [←umean_equiv E,umean_prod,←umean_add]
  apply umean_congr
  intro d
  simp only [loop,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,rest,now]
  cases get s d <;> simp only [umean_const,add_zero,zero_add,play]

theorem retry (clean : S → Prop) (safe : ∀ s, clean s → ∀ d, clean (next s d))
    (f u : L → X → ℚ) (v : ℚ) (h : ∀ s, clean s →
      umean D (now get e s f) = umean D (now get e s u) * v)
    (s : S) (hs : clean s) (n : ℕ) :
    play get e next s f n = play get e next s u n * v := by
  induction n generalizing s with
  | zero => simp only [play,loop,umean_const,zero_mul]
  | succ n ih =>
    rw [split,split,h _ hs,add_mul,←umean_mul_right (rest get e next s u n) v]
    congr 1
    apply umean_congr
    intro d
    unfold rest
    cases get s d with
    | none => exact ih _ (safe s hs d)
    | some _ => exact (zero_mul _).symm

omit [Fintype D] [Nonempty D] in
theorem range (s : S) (n : ℕ) (ts : Fin n → D) :
    let v := loop get e next (fun _ _ _ => 1) n s ts
    0 ≤ v ∧ v ≤ 1 := by
  induction n generalizing s with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop]
    cases get s (ts 0) with
    | none => exact ih _ _
    | some _ => exact ⟨zero_le_one, le_rfl⟩

theorem play_unit (s : S) (n : ℕ) :
    0 ≤ play get e next s (fun _ _ => 1) n ∧ play get e next s (fun _ _ => 1) n ≤ 1 := by
  refine ⟨umean_nonneg fun ts => (range get e next s n ts).1,?_⟩
  exact (umean_mono fun ts => (range get e next s n ts).2).trans_eq (umean_const _ _)
theorem success (s : S) (n : ℕ) (h : 0 < umean D (now get e s (fun _ _ => 1))) :
    0 < play get e next s (fun _ _ => 1) (n+1) := by
  rw [split]
  refine add_pos_of_pos_of_nonneg h (umean_nonneg fun d => ?_)
  unfold rest
  cases get s d with
  | some _ => exact le_rfl
  | none => exact (play_unit get e next (next s d) n).1

#print axioms retry
#print axioms play_unit
end
end Short2755.Primary.RootGame.CountCert.Loop
