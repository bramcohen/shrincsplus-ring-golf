import Uniform2754ChainLateProofLastPoints
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
theorem transfer (k : Fin 3) {n i height : ℕ} {xs : List (Cover.Mark (Fin n))}
    {p : Tapes (Fin n)} (x : Ticket)
    (e : Cover.Complete (firstFrame k x i) p (i+1) height xs) (hh : height≤11)
    (R U C : Finset (Fin n)) (d₁ : Disjoint U R) (d₂ : Disjoint C (R ∪ U))
    (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs ∧ (z a).key=a)
    (bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤46)
    (valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner)
    (stable : ∀ a ∈ R, available k (r a) (i+1+(z a).i) (H a))
    (untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y ≠ Event.owner k x))
    (center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (stay : ∀ a ∈ C, available k (i+1) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ R ∪ U ∪ C, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ R, dated (i+1) (r a) (d a) : ℕ) : ℚ) *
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
      0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤46 := by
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
variable {k : Fin 3} {n i m : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

structure Description (k : Fin 3) (n i m : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop)
    (rates : Fin n → ℚ) (T : Finset (Fin n)) (A : Bucket n → Prop) where
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  z : Fin n → Cover.Mark (Fin n)
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  height : ℕ
  p : Tapes (Fin n)
  xs : List (Cover.Mark (Fin n))
  size : xs.length=m
  validCover : Cover.Complete (firstFrame k x i) p (i+1) height xs
  cap : height≤11
  split : T=R ∪ U ∪ C
  left : Disjoint U R
  right : Disjoint C (R ∪ U)
  marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs ∧ (z a).key=a
  bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤46
  valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4
  site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a)
  unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner
  stable : ∀ a ∈ R, available k (r a) (i+1+(z a).i) (H a)
  untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y ≠ Event.owner k x)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1)
  stay : ∀ a ∈ C, available k (i+1) (i+1+(z a).i) (H a)
  covered : ∀ b, A b → history H b ∧ ∀ a ∈ T, matchesAt k (Event.path k x) i (z a) (b a)
  priced : ∀ a ∈ T, datedRate i U C r d a ≤ rates a

theorem descriptionCost (v : Description k n i m x H rates T A) :
    probability A ≤ probability (history H) * sizeFactor m *
      ∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048) := by
  let g := degreeScale k.val (i+1)
  have one : 1≤g := le_max_left ..
  have nn : 0≤g := by linarith
  have fee := datedPrice i v.R v.U v.C v.left v.right v.r v.d g one
  rw [←v.split] at fee
  have up := transfer k x v.validCover v.cap v.R v.U v.C v.left v.right v.z v.r v.d v.inner H
    v.marks v.bounds v.valid v.site v.unique v.stable v.untouched v.center v.stay
  rw [v.size,←v.split] at up
  have pos : 0 ≤ sizeFactor m := by unfold sizeFactor; split <;> norm_num
  refine (probMono v.covered).trans (up.trans ?_)
  have hi : (∏ a ∈ T, datedRate i v.U v.C v.r v.d a * (g/2048)) ≤
      ∏ a ∈ T, rates a * (g/2048) := by
    apply prod_le_prod
    · intro a _
      unfold datedRate
      split_ifs <;> positivity
    intro a ha
    exact mul_le_mul_of_nonneg_right (v.priced a ha) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee.trans hi) (mul_nonneg (probNN _) pos))
  unfold sizeFactor
  dsimp only [g]
  exact le_of_eq (by ring)


#print axioms descriptionCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
