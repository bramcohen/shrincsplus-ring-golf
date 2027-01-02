import Alias29ContactsPairProgress
import Alias29ContactsPairQuotes
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500
section
open Contacts Finset Batch
def Checked (k : Fin 3) (q : ℕ) (seen : Bool) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) seen Q ≤ proposed k.val q / (2:ℚ)^192

theorem bound (k : Fin 3) (q : ℕ) (seen : Bool) (h : Checked k q seen) :
    occurrenceCost shallow k q + (if seen then occurrenceCost directHit k q else 0)
      ≤ targetPrice k q := by
  obtain ⟨Q,t,u⟩ := h
  exact (limit k q seen Q t).trans (mul_le_mul_of_nonneg_left u (Load.capPos _))

theorem tiers (k : Fin 3) (q : ℕ) (l : 28<q) (h : q<edgeCut k) :
    q ≤ tierAt k q ∧ tierAt k q < edgeCut k ∧ tierAt k (tierAt k q) = tierAt k q := by
  have t : ∀ k : Fin 3, ∀ i : Fin 74, 28 < i.val → i.val<edgeCut k →
      i.val ≤ tierAt k i.val ∧ tierAt k i.val < edgeCut k ∧ tierAt k (tierAt k i.val) = tierAt k i.val := by
    decide +kernel
  exact t k ⟨q,by unfold edgeCut at h;split_ifs at h <;> omega⟩ l h

theorem lowCharge (h : ∀ k : Fin 3, ∀ i : Fin 28, Checked k (i.val+1) false) :
    smallBill pairedRate ≤ 2197/10^6 := by
  apply le_trans _ lowBudget
  apply tableMono
  intro k i
  change occurrenceCost shallow k (i.val+1) ≤ _
  simpa only [Bool.false_eq_true,if_false,add_zero] using bound k _ false (h k i)

theorem largeCharge (h : ∀ k q, 28 < q → q < edgeCut k → tierAt k q=q → Checked k q true) :
    largeBill (during bothRate) ≤ 62/10^6 := by
  apply le_trans _ highBudget
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,b,c⟩ := tiers k q l u
    exact (tier k q a).trans (bound k _ true (h k _ (l.trans_le a) b c))
  exact le_rfl
#print axioms lowCharge
#print axioms largeCharge
end

open Contacts Paths Finset
open scoped Classical
def starting (u q : ℕ) (seen : Bool) (F : Scalar) :=
  (∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * F false seen (origin k))) / (u:ℚ)^q

def validState (w : Window) (q : ℕ) :=
  within w.x w.tx ∧ within w.y w.ty ∧ within w.z w.tz ∧ w.k+w.x+w.y+w.z ≤ q

abbrev Schedule := ℕ → Bool → Bool → Window → ℕ → ℕ → ℚ

structure Certificate (u q : ℕ) (F : ℕ → Scalar) (A : Schedule) : Prop where
  pos : ∀ b, b<11 → ∀ i j w, validState w q → ∀ a l, 0 ≤ A b i j w a l
  terminal : ∀ i j (g : Fin q → Status) w, Fits 11 g w → average finalFee i j g ≤ F 11 i j w
  kernel : ∀ b, b<11 → ∀ i j (g : Fin q → Status) w, Fits b g w →
    ∀ p, weight g u b p ≠ 0 → avg (fun x => oriented g u b x (F (b+1)) w i j p) ≤
      A b i j w (load p false) (load p true)
  arithmetic : ∀ b, b<11 → ∀ i j w, validState w q →
    row q (capBase w u b q) (capCode w u b q) (den u b) (A b i j w) ≤ F b i j w

variable {u q : ℕ} {F : ℕ → Scalar} {A : Schedule}
theorem reduction (hu : Width u) (h : Certificate u q F A) (n : ℕ) (l : n≤11)
    (i j : Bool) (g : Fin q → Status) (w : Window) (t : Fits (11-n) g w) :
    expected u defer finalFee n i j g ≤ F (11-n) i j w := by
  induction n generalizing i j g w with
  | zero => rw [expectedZero];exact h.terminal i j g w t
  | succ n ih =>
    let b := 11-(n+1)
    have hb : b<11 := by unfold b;omega
    have v : validState w q :=
      ⟨t.capX,t.capY,t.capZ,by simpa only [Fintype.card_fin] using t.size⟩
    have c := capacity t hu hb
    simp only [Fintype.card_fin] at c
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans _ (h.arithmetic b hb i j w v)
    refine stepBound q _ _ _ (A b i j w) g u b (expected u defer finalFee n) i j c ?_ (h.pos b hb i j w v)
    intro p a
    apply le_trans _ (h.kernel b hb i j g w t p a)
    apply avgMono
    intro x
    apply compress t x i j p a
    rw [show b+1=11-n by unfold b;omega]
    exact ih (by omega)

theorem scalar (hu : Width u) (h : Certificate u q F A) (seen : Bool) :
    normalized u seen (exactFee u (H:=Fin q)) ≤ starting u q seen (F 0) := by
  let f (k : ℕ) := ((u-1:ℕ):ℚ)^(q-k) * F 0 false seen (origin k)
  have z : starting u q seen (F 0) = (∑ K : Finset (Fin q), f K.card) / (u:ℚ)^q := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  rw [normalized,z,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [Fintype.card_fin,f]
  exact mul_le_mul_of_nonneg_left (reduction hu h 11 le_rfl _ _ _ _ (rootFits K)) (by positivity)

theorem checkedFrom (k : Fin 3) (seen : Bool)
    (h : Certificate (Event.width k) q F A)
    (p : starting (Event.width k) q seen (F 0) ≤ proposed k.val q / (2:ℚ)^192) :
    Checked k q seen := by
  have t := exactProof (H:=Fin q) (Event.width k)
  exact ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (scalar (widthOK k) h seen).trans p⟩
#print axioms checkedFrom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
