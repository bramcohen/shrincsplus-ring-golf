import Alias29ExternalTarget
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (firstCount endpoint debit every conditionalBill)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem switchMean {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (f a)) = umean B (fun b => umean A (fun a => f a b)) := by
  unfold umean
  simp only [←sum_div]
  rw [sum_comm,div_div,div_div,mul_comm]

theorem monoMean {A : Type} [Fintype A] {f g : A → ℚ} (h : ∀ i, f i ≤ g i) :
    umean A f ≤ umean A g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem capMean {A : Type} [Fintype A] [Nonempty A] {f : A → ℚ} {b : ℚ} (h : ∀ i, f i ≤ b) :
    umean A f ≤ b := (monoMean (g:=fun _ => b) h).trans_eq (umean_const A b)

variable (k : Fin 3) {q : ℕ}
def major (v : Fin q → Packed k) (t : Packed k) : ℚ :=
  eval (start k t.1) (direction (k:=k) t.1) (endpoint t.1.val t.2.1.1) v t.2.1.2 *
    startDigit t.2.2.1
theorem major_le (xs : Fin q → Ticket) (x : Ticket) :
    Masks.ind (header k xs x) ≤ major k (fun i => pack k (xs i)) (pack k x) := by
  unfold major eval startDigit Masks.ind
  by_cases h : header k xs x
  · have e := h.2.2.2
    rw [show terminal k ∘ xs = fun i => out (pack k (xs i)).1.val (pack k (xs i)).2.1 from
      funext fun i => pack_end k (xs i),pack_end] at e
    have d : Paths.ordinary (pack k x).2.2.1 0 = 0 := h.2.1
    rw [if_pos h,if_pos (project k xs x h),if_pos e,if_pos d,one_mul]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem major_mean (hq : q ≤ 98) :
    umean (Fin q → Packed k) (fun v => umean (Packed k) (major k v)) ≤ debit k q := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty (Prefix k) := ⟨(pack k (Classical.arbitrary Ticket)).1⟩
  rw [switchMean]
  rw [umean_prod]
  apply capMean
  intro p
  rw [←switchMean (fun v t => major k v (p,t))]
  let f := fun (v : Fin q → Packed k) (w : Fresh) =>
    eval (start k p) (direction (k:=k) p) (endpoint p.val w) v
  have hh (v : Fin q → Packed k) :
      umean (Pairing × Paths.Vector11 × Other k) (fun t => major k v (p,t)) =
      umean Fresh (fun w => umean Column (f v w)) * (firstCount/255) := by
    have e := umean_prod_mul (fun t : Pairing => f v t.1 t.2)
      (fun t : Paths.Vector11 × Other k => startDigit t.1)
    rw [umean_prod_fst startDigit,first_mean,umean_prod (fun t : Pairing => f v t.1 t.2)] at e
    exact e
  simp only [hh]
  rw [umean_mul_right,switchMean,←umean_mul_right]
  apply capMean
  intro w
  have e := every k q (start k p,direction (k:=k) p,endpoint p.val w)
  rw [conditionalBill,if_pos hq] at e
  exact (eval_mean k q _ _ _).le.trans e

theorem transfer {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (g : (Fin q → B) → B → ℚ) :
    umean (Fin q → A) (fun xs => umean A (fun x => g (fun i => e (xs i)) (e x))) =
    umean (Fin q → B) (fun ys => umean B (g ys)) := by
  refine Eq.trans ?_ (umean_equiv (Equiv.piCongrRight (fun _ : Fin q => e)) (fun v => umean B (g v)))
  apply umean_congr
  intro xs
  exact umean_equiv e (g (fun i => e (xs i)))

theorem detached (q : ℕ) :
    umean (Fin q → Ticket) (fun xs => umean Ticket (fun x => Masks.ind (header k xs x))) ≤
      debit k q := by
  by_cases hq : q ≤ 98
  · refine (monoMean (fun xs => monoMean (major_le k xs))).trans ?_
    exact (transfer (q:=q) (pack k) (major k)).le.trans (major_mean k hq)
  · rw [debit,if_neg hq]
    apply capMean
    intro xs
    apply capMean
    intro x
    unfold Masks.ind
    split <;> norm_num

#print axioms detached
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
