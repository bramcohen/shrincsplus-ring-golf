import Uniform2754ChainWarmProofTraceShadowTransition

namespace WarmCore.Intake.Shadow
open Token Finset

/-- A valid source for the age and fee guards. -/
def Valid (q k i g F G : ℕ) : Prop :=
  k+i+g ≤ q ∧ F ≤ min i 1 ∧ G ≤ min g 1

instance (q k i g F G : ℕ) : Decidable (Valid q k i g F G) := by
  unfold Valid
  infer_instance

/-- The first flag may be one even at i = 0, until the eligibility filter. -/
def InLoad (q k i g c F G C : ℕ) : Prop :=
  Valid q (k+i) g c G C ∧ F ≤ 1

instance (q k i g c F G C : ℕ) : Decidable (InLoad q k i g c F G C) := by
  unfold InLoad
  infer_instance

def restrictW (q : ℕ) (W : Occupancy) : Occupancy := fun k i g c F G C =>
  if InLoad q k i g c F G C then W k i g c F G C else 0

def restrictV (q : ℕ) (V : Samples) : Samples := fun k i g F G m =>
  if Valid q k i g F G then V k i g F G m else 0

private theorem acc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    accumulate f n = accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accumulate, accumulate, h n (by omega), ih (fun i hi => h i (by omega))]

theorem fold_restrict {q k i g F G : ℕ} (v : Valid q k i g F G)
    (W : Occupancy) (a b R : ℕ) :
    foldAge (restrictW q W) q a b R k i g F G = foldAge W q a b R k i g F G := by
  apply acc_congr
  intro c hc
  apply acc_congr
  intro C hC
  have hv : InLoad q k i g c F G C := by
    unfold InLoad Valid
    unfold Valid at v
    omega
  rw [restrictW, if_pos hv]

theorem entries_restrict {q l i g F G : ℕ} (v : Valid q l i g F G)
    (V : Samples) {n t : ℕ} (hn : n ≤ l) (ht : t ≤ n) :
    entries (restrictV q V) l i g F G n t = entries V l i g F G n t := by
  apply acc_congr
  intro h hh
  unfold feed
  split
  · rfl
  next he =>
    have hv : Valid q (l-n) i (g+t) F (G+h) := by
      unfold Valid at *
      omega
    rw [restrictV, if_pos hv]

theorem raw_restrict {q l i g F G : ℕ} (v : Valid q l i g F G)
    (V : Samples) (D : Sheet) (j : ℕ) :
    rawFee l (entries (restrictV q V) l i g F G) D j = rawFee l (entries V l i g F G) D j := by
  apply acc_congr
  intro n hn
  apply acc_congr
  intro t ht
  rw [entries_restrict v V (Nat.le_of_lt_succ hn) (Nat.le_of_lt_succ ht)]

theorem unpack_age_valid {σ : Type} {N q k i g F G : ℕ} (hq : q ≤ N)
    (v : Valid q k i g F G) (a b m : ℕ) (ha : 0 < a) (hρ : 1 ≤ (b:ℚ)/a)
    (pick : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ) (W : Occupancy) (w : σ → ℚ)
    (hw : ∀ k i g c F G C, w (pick k i g c F G C) = (restrictW q W k i g c F G C : ℚ))
    (fit : foldAge W q a b 1 k i g F G < large) :
    (paddedAge N q (k+i+g) m hρ (fun c C => pick k i g c F G C)).eval w =
      exactSample W q a b k i g F G m := by
  have hz (c : ℕ) (hc : c > q-(k+i+g)) (C : ℕ) (_ : C ≤ min c 1) :
      w (pick k i g c F G C) = 0 := by
    have h : ¬ InLoad q k i g c F G C := by unfold InLoad Valid; omega
    rw [hw, restrictW, if_neg h, Nat.cast_zero]
  rw [eval_paddedAge hq a b k i g F G m ha hρ pick w hz,
    eval_ageRow pick q a b k i g F G m (restrictW q W) w hw
      (by rw [fold_restrict v]; exact fit)]
  unfold exactSample
  rw [fold_restrict v]

#print axioms raw_restrict
#print axioms unpack_age_valid
end WarmCore.Intake.Shadow
