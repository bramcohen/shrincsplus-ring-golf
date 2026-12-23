import Uniform2754ChainThreeProject
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project

/-- Positive summands of the grant. The empty choice covers the case of
zero demand. The other choices specify a label and one marker. -/
abbrev Extra (n e : ℕ) :=
  Option (Fin n × (Σ i : Fin (8-e+1), Fin (2^i.val/2+1)))

abbrev Atom (n : ℕ) := Σ e : Fin 4, Extra n e.val

def needed (n : ℕ) (j : Fin 44) (e : ℕ) :=
  if cubic j then 0 else demand n (Ordinary2754.cap n) j e

def fraction (j : Fin 44) (e : ℕ) : Extra n e → ℚ
  | none => if needed n j e = 0 then 1 else 0
  | some (_,⟨i,x⟩) => if needed n j e = 0 then 0 else point (needed n j e) e i.val x.val

def matchesExtra (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r : Ticket) : Extra n e → Prop
  | none => True
  | some (l,⟨i,x⟩) => outside j e g k a r l i.val x.val

theorem fractionNN (j : Fin 44) (e : ℕ) (p : Extra n e) : 0 ≤ fraction j e p := by
  cases p with
  | none => simp only [fraction];split <;>norm_num
  | some p => simp only [fraction];split;exact le_rfl;exact pointNN ..

theorem meterSum (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r : Ticket) :
    meter j g k a r e =
      ∑ p : Extra n e, fraction j e p * Masks.ind (matchesExtra j e g k a r p) := by
  rw [Fintype.sum_option]
  by_cases h : needed n j e = 0
  · have m : meter j g k a r e = 1 := by
      unfold meter
      split
      · rfl
      next no =>
        simp only [needed,if_neg no] at h
        simp only [charge,h,if_true]
    simp [m,fraction,h,matchesExtra,Masks.ind]
  have c : ¬cubic j := fun yes => h (by simp [needed,yes])
  rw [meter,if_neg c]
  simp only [needed,if_neg c] at h ⊢
  simp only [charge,fraction,needed,if_neg c,if_neg h,zero_mul,zero_add,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [witness,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun x _ => ?_
  unfold Masks.ind
  rw [matchesExtra, mul_ite, mul_one, mul_zero]

def Holds (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (r : Ticket) (b : Bucket (n+1)) (p : Atom n) :=
  let a := fun i : Fin n => b i.succ
  let z := draw k (b 0)
  getHead (cut j s hj) z = prescribed j s hj k r ∧
  Event.turn (a (g 2)) (cut j s hj).val = (firstFrame k r j.val).turnBit false ∧
  initial j s g k a r ∧
  passesUntil (remaining j) (test j (s,g) a r z) p.1.val ∧
  matchesExtra j p.1.val g k a r p.2

def cost (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (p : Atom n) :=
  (Event.width k : ℚ) * 2^(cut j s hj).val * 2 * fraction j p.1.val p.2

theorem costNN (hj : j.val ≤ 27) (p : Atom n) : 0 ≤ cost j s hj k p := by
  exact mul_nonneg (by positivity) (fractionNN ..)

private theorem joint (P Q : Prop) : Masks.ind (P ∧ Q) = Masks.ind P * Masks.ind Q := by
  by_cases h : P <;> simp [Masks.ind,h]

private theorem select (P : Prop) [Decidable P] (a : ℚ) :
    (if P then a else 0) = Masks.ind P * a := by
  by_cases h : P <;> simp [Masks.ind,h]

theorem historySum (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (r : Ticket) (b : Bucket (n+1)) :
    historyFee j s hj g k r b = ∑ p : Atom n, cost j s hj k p * Masks.ind (Holds j s hj g k r b p) := by
  simp only [historyFee,stopped,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Holds,cost,joint,meterSum,select, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

#print axioms historySum

def feasible (j : Fin 44) (s k : Fin 3) (p : Atom n) : Prop :=
  (6 ≤ k.val+j.val ∨ s=2) ∧
  match p.2 with
  | none => True
  | some (_,⟨i,_⟩) => 6 ≤ k.val+(j.val+p.1.val)+i.val

theorem Holds.feasible {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    Project.feasible j s k p := by
  let a := fun i : Fin n => b i.succ
  have h₀ := originAge (a:=a) h.2.2.1.2.1
  have h₂ := originAge (a:=a) h.2.2.1.2.2.2
  constructor
  · fin_cases s <;> simp [Ordinary2754.Triple.far,Ordinary2754.Triple.near] at h₀ h₂ ⊢ <;> omega
  obtain ⟨e,_|⟨l,i,x⟩⟩ := p
  · trivial
  exact originAge (a:=a) (r:=r) (k:=k) (v:=l) (j:=j.val+e.val)
    (i:=i.val) (x:=x.val) h.2.2.2.2.2.2

/-- It suffices to cover each feasible positive witness separately.
Different witnesses can use different numbers of rows, including zero. -/
theorem atomCover {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)}
    {rows : Atom n → ℕ} (f : ∀ p, Fin (rows p) → Prop)
    (w : ∀ p, Fin (rows p) → ℚ) (positive : ∀ p l, 0 ≤ w p l)
    (cover : ∀ p, feasible j s k p → 0 < fraction j p.1.val p.2 → Holds j s hj g k r b p →
      1 ≤ ∑ l, w p l * Masks.ind (f p l)) :
    historyFee j s hj g k r b ≤
      ∑ t : Σ p, Fin (rows p), cost j s hj k t.1 * w t.1 t.2 * Masks.ind (f t.1 t.2) := by
  rw [Fintype.sum_sigma,historySum]
  refine sum_le_sum fun p _ => ?_
  simp only [mul_assoc,← mul_sum]
  by_cases hp : 0 < fraction j p.1.val p.2
  · apply mul_le_mul_of_nonneg_left _ (costNN ..)
    by_cases h : Holds j s hj g k r b p
    · simpa only [Masks.ind,if_pos h] using cover p h.feasible hp h
    simp only [Masks.ind,if_neg h]
    exact sum_nonneg fun l _ => mul_nonneg (positive p l) (by split <;> norm_num)
  have h := le_antisymm (le_of_not_gt hp) (fractionNN ..)
  simp only [cost,h,mul_zero,zero_mul,le_refl]

#print axioms atomCover

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
