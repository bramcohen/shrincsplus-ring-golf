import Uniform2754HighSourceAggregate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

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
  bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤44
  valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4
  site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a)
  unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner
  stable : ∀ a ∈ R, stableUntil k (r a) (i+1+(z a).i) (H a)
  untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y ≠ Event.owner k x)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1)
  stay : ∀ a ∈ C, stableUntil k (i+1) (i+1+(z a).i) (H a)
  covered : ∀ b, A b → history H b ∧ ∀ a ∈ T, matchesAt k (Event.path k x) i (z a) (b a)
  priced : ∀ a ∈ T, baseRate i U C r d a ≤ rates a

def sizeFactor (m : ℕ) : ℚ := if 11 ≤ m then 2 else 1

theorem descriptionCost (v : Description k n i m x H rates T A) :
    probability A ≤ probability (history H) * sizeFactor m *
      ∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048) := by
  let g := degreeScale k.val (i+1)
  have one : 1≤g := le_max_left ..
  have nn : 0≤g := by linarith
  have fee := priceAssigned i v.R v.U v.C v.left v.right v.r v.d g one
  rw [←v.split] at fee
  have up := transfer k x v.validCover v.cap v.R v.U v.C v.left v.right v.z v.r v.d v.inner H
    v.marks v.bounds v.valid v.site v.unique v.stable v.untouched v.center v.stay
  rw [v.size,←v.split] at up
  have pos : 0 ≤ sizeFactor m := by unfold sizeFactor; split <;> norm_num
  refine (probMono v.covered).trans (up.trans ?_)
  have hi : (∏ a ∈ T, baseRate i v.U v.C v.r v.d a * (g/2048)) ≤
      ∏ a ∈ T, rates a * (g/2048) := by
    apply prod_le_prod
    · intro a _
      unfold baseRate
      split_ifs <;> positivity
    intro a ha
    exact mul_le_mul_of_nonneg_right (v.priced a ha) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee.trans hi) (mul_nonneg (probNN _) pos))
  unfold sizeFactor
  dsimp only [g]
  exact le_of_eq (by ring)

theorem sourceMoment (k : Fin 3) (i m j : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop)
    (s : Finset (Fin n)) (rates : Fin n → ℚ) (A : Bucket n → Prop)
    (B : Finset (Fin n) → Equiv.Perm (Fin j) → Bucket n → Prop)
    (cover : ∀ b, A b → ∃ t ∈ s.powersetCard j, ∃ σ, B t σ b)
    (each : ∀ t ∈ s.powersetCard j, ∀ σ, (∃ b, B t σ b) →
      Nonempty (Description k n i m x H rates t (B t σ)))
    (positive : ∀ a, 0 ≤ rates a) :
    probability A ≤ probability (history H) * sizeFactor m *
      (orderedCost s rates j * (degreeScale k.val (i+1)/2048)^j) := by
  rw [←scaleProd]
  apply orderedUnion A s j _ _ B cover
  intro t ht σ
  by_cases h : ∃ b, B t σ b
  · obtain ⟨v⟩ := each t ht σ h
    exact descriptionCost v
  have zero : probability (B t σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp h]
  rw [zero]
  have pos : 0 ≤ sizeFactor m := by unfold sizeFactor;split <;> norm_num
  have nn : 0≤degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  exact mul_nonneg (mul_nonneg (probNN _) pos) (prod_nonneg fun a _ => mul_nonneg (positive a) (by positivity))
#print axioms sourceMoment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
