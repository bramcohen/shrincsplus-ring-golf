import Uniform2754HighSourceMixed
import Uniform2754HighSourcePay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
/-- A fixed complete first-use assignment. The three populations are
released labels, untouched off-center labels and centered survivors. -/
theorem transfer (k : Fin 3) {n i height : ℕ} {xs : List (Cover.Mark (Fin n))}
    {p : Tapes (Fin n)} (x : Ticket)
    (e : Cover.Complete (firstFrame k x i) p (i+1) height xs) (hh : height≤11)
    (R U C : Finset (Fin n)) (d₁ : Disjoint U R) (d₂ : Disjoint C (R ∪ U))
    (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs ∧ (z a).key=a)
    (bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤44)
    (valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner)
    (stable : ∀ a ∈ R, stableUntil k (r a) (i+1+(z a).i) (H a))
    (untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y ≠ Event.owner k x))
    (center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (stay : ∀ a ∈ C, stableUntil k (i+1) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ R ∪ U ∪ C, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ R, baseFee (i+1) (r a) * priorFee (d a) : ℕ) : ℚ) *
        (if 11≤xs.length then 2 else 1) / 2048^R.card) *
        (degreeScale k.val (i+1)/2048)^U.card * (2/2048)^C.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let G := includeHits H P R
  let J := includeHits G P U
  have left (a : Fin n) (h : a∈R) : a ∈ R ∪ U ∪ C :=
    mem_union_left _ (mem_union_left _ h)
  have right (a : Fin n) (h : a∈U) : a ∈ R ∪ U ∪ C :=
    mem_union_left _ (mem_union_right _ h)
  have shape (a : Fin n) (h : a∈R ∪ U ∪ C) :
      0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44 := by
    have m := (Cover.Band.Trail.after _ e _ (marks a h).1).1.2
    exact ⟨m.1,m.2.1,bounds a h⟩
  have first := assigned k (w:=Event.path k x) (i:=i) e hh R z r d inner H
    (fun a h => marks a (left a h)) valid site unique (fun a h => bounds a (left a h)) stable
  have second := offAssignments k i x U z G (fun a h =>
    (unchanged (P:=P) (H:=H) (Finset.disjoint_left.mp d₁ h)).trans (untouched a h))
    (fun a h => shape a (right a h))
  have keep (a : Fin n) (h : a∈C) : J a=H a := by
    have v := Finset.disjoint_left.mp d₂ h
    exact (unchanged (H:=G) (P:=P) (s:=U) (fun hu => v (mem_union_right _ hu))).trans
      (unchanged (H:=H) (P:=P) (s:=R) (fun hr => v (mem_union_left _ hr)))
  have third := centerAssignments k (i:=i) x C z J (by
    intro a h
    rw [keep a h]
    exact center a h) (fun a h => shape a (mem_union_right _ h)) (by
      intro a h
      rw [keep a h]
      exact stay a h)
  have nn : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  have e₁ : history G = (fun b : Bucket n => history H b ∧
      ∀ a ∈ R, matchesAt k (Event.path k x) i (z a) (b a)) := included H P R
  have e₂ : history J = (fun b : Bucket n => history G b ∧
      ∀ a ∈ U, matchesAt k (Event.path k x) i (z a) (b a)) := included G P U
  rw [←e₁] at first
  rw [←e₂] at second
  refine le_trans ?_ (third.trans (mul_le_mul_of_nonneg_right
    (second.trans (mul_le_mul_of_nonneg_right first
      (pow_nonneg (div_nonneg nn (by norm_num : (0:ℚ)≤2048)) _)))
    (by positivity : (0:ℚ)≤(2/2048)^C.card)))
  apply probMono
  intro b h
  refine ⟨?_,fun a ha => h.2 a (mem_union_right _ ha)⟩
  rw [e₂,e₁]
  exact ⟨⟨h.1,fun a ha => h.2 a (left a ha)⟩,fun a ha => h.2 a (right a ha)⟩
#print axioms transfer
end

open scoped Classical
variable {n : ℕ}

theorem orderedUnion {Ω : Type} [Fintype Ω] (A : Ω → Prop) (s : Finset (Fin n))
    (j : ℕ) (r : Fin n → ℚ) (mass : ℚ)
    (B : Finset (Fin n) → Equiv.Perm (Fin j) → Ω → Prop)
    (cover : ∀ b, A b → ∃ t ∈ s.powersetCard j, ∃ σ, B t σ b)
    (each : ∀ t ∈ s.powersetCard j, ∀ σ, probability (B t σ) ≤ mass * ∏ a ∈ t, r a) :
    probability A ≤ mass * orderedCost s r j := by
  rw [orderedCost,subsetCost,mul_sum,mul_sum]
  refine bucketUnion A _ (fun t b => ∃ σ, B t σ b) _ cover ?_
  intro t ht
  have q := bucketUnion (fun b => ∃ σ, B t σ b) univ (B t)
    (fun _ => mass * ∏ a ∈ t, r a)
    (fun _ h => by obtain ⟨σ,g⟩ := h;exact ⟨σ,mem_univ _,g⟩)
    (fun σ _ => each t ht σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at q
  exact q.trans (le_of_eq (by ring))

def baseRate (i : ℕ) (U C : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (a : Fin n) : ℚ :=
  if a∈C then 2 else if a∈U then 1 else baseFee (i+1) (r a) * priorFee (d a)

theorem scaleProd (s : Finset (Fin n)) (r : Fin n → ℚ) (q : ℚ) (j : ℕ) :
    orderedCost s (fun a => r a * q) j = orderedCost s r j * q^j := by
  rw [orderedCost,orderedCost,subsetCost,subsetCost,mul_assoc, sum_mul]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

theorem priceAssigned (i : ℕ) (R U C : Finset (Fin n)) (d₁ : Disjoint U R)
    (d₂ : Disjoint C (R ∪ U)) (r : Fin n → ℕ) (d : Fin n → ℤ) (g : ℚ) (one : 1≤g) :
    (((∏ a ∈ R, baseFee (i+1) (r a) * priorFee (d a) : ℕ) : ℚ) / 2048^R.card) *
        (g/2048)^U.card * (2/2048)^C.card ≤
    ∏ a ∈ R ∪ U ∪ C, baseRate i U C r d a * (g/2048) := by
  rw [prod_union d₂.symm,prod_union d₁.symm]
  have pos : 0≤g := by linarith
  have ub (a : Fin n) (ha : a∈U) : baseRate i U C r d a=1 := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_right R ha)
    simp [baseRate,e,ha]
  have rb (a : Fin n) (ha : a∈R) : baseRate i U C r d a =
      ((baseFee (i+1) (r a) * priorFee (d a):ℕ):ℚ) := by
    have e := Finset.disjoint_right.mp d₂ (mem_union_left U ha)
    simp [baseRate,e,Finset.disjoint_right.mp d₁ ha]
  have cb (a : Fin n) (ha : a∈C) : baseRate i U C r d a=2 := by simp [baseRate,ha]
  simp only [prod_mul_distrib,prod_const,prod_congr rfl rb,prod_congr rfl ub,
    prod_congr rfl cb,one_pow,one_mul,Nat.cast_prod,Nat.cast_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul _ le_rfl (by positivity) (by positivity)
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)) (by positivity)
  · rw [←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
#print axioms orderedUnion
#print axioms priceAssigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
