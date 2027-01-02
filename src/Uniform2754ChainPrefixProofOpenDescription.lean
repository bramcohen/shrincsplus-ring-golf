import Uniform2754ChainPrefixProofOpenPrice
import Uniform2754ChainLateProofDated
import Uniform2754ChainLateProofLastPoints
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open Reentry.Ordinary2754


variable {i : ℕ} {p : Tapes (Fin n)} {y g : ℤ} {xs ys : Demand n}
def sideFees (w : Path) (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) :=
  ∀ (s : Finset (Fin n)) (z : (Fin n) → Cover.Mark (Fin n)) (r : (Fin n) → ℕ) (d : (Fin n) → ℤ) (inner : (Fin n)),
    (∀ a ∈ s, z a ∈ xs ∧ (z a).key=a) →
    (∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4) →
    (∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a)) →
    (∀ a ∈ s, r a=i+1 → d a=1 → a=inner) →
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, baseFee (i+1) (r a) * priorFee (d a)) * 2


theorem feeSplit (e : Split (siblingFrame w i) p (i+1) y g xs ys) :
    sideFees w p i (xs++ys) := by
  intro s z r d inner marks valid site unique
  have all (a : Fin n) (ha : a ∈ s) : 2^(11-(i+1-r a+(z a).i)) ≤
      (baseFee (i+1) (r a) * priorFee (d a)) * (if a=inner then 2 else 1) := by
    obtain ⟨mem,key⟩ := marks a ha
    obtain ⟨pos,time,lo,hi⟩ := valid a ha
    have start : (releaseFrame w i (r a)).atSite 0 (p.pos (z a).key (r a)) (d a) := by
      rw [key]
      exact site a ha
    have mark : (siblingFrame w i).marker p (i+1) (z a).i (z a).x (z a).key := by
      rcases List.mem_append.mp mem with h|h
      · exact (Band.sided e.before _ h).1.2
      exact (Band.sided e.after _ h).1.2
    obtain ⟨h,b,last,t⟩ := physicalRelease time start mark
    rcases (ageFees lo hi pos time b last t).1 with good | ⟨u,v,_,q,base⟩
    · exact good.trans (Nat.le_mul_of_pos_right _ (by split <;> decide))
    rw [if_pos (unique a ha u v),q,base,v]
    decide
  have bound := prod_le_prod (fun _ _ => Nat.zero_le _) all
  rw [prod_mul_distrib,prod_ite_eq'] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (by split <;> decide))

end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open Reentry.Ordinary2754


variable {i : ℕ} {p : Tapes (Fin n)} {y g : ℤ} {xs ys : Demand n}
open LateCount.Full
theorem sideDated (e : Split (siblingFrame w i) p (i+1) y g xs ys)
    (s : Finset (Fin n)) (z : (Fin n) → Cover.Mark (Fin n)) (r : (Fin n) → ℕ) (d : (Fin n) → ℤ) (inner : (Fin n))
    (marks : ∀ a ∈ s, z a ∈ (xs++ys) ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner) :
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, dated (i+1) (r a) (d a)) * 2 := by
  let cheap := fun a => baseFee (i+1) (r a) * priorFee (d a) ≤ 2^(11-(i+1-r a))
  have g := feeSplit e (s.filter cheap) z r d inner
    (fun a ha => marks a (mem_filter.mp ha).1) (fun a ha => valid a (mem_filter.mp ha).1)
    (fun a ha => site a (mem_filter.mp ha).1) (fun a ha => unique a (mem_filter.mp ha).1)
  rw [←prod_filter_mul_prod_filter_not s cheap,←prod_filter_mul_prod_filter_not s cheap (fun a => dated (i+1) (r a) (d a)),mul_right_comm _ _ 2]
  apply Nat.mul_le_mul
  · refine g.trans_eq (congrArg (· * _) (prod_congr rfl ?_))
    exact fun a ha => (min_eq_left (show cheap a from (mem_filter.mp ha).2)).symm
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro a ha
    rw [dated,min_eq_right (le_of_not_ge (show ¬cheap a from (mem_filter.mp ha).2))]
    exact Nat.pow_le_pow_right (by decide) (by omega)


end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open Reentry.Ordinary2754


variable {i : ℕ} {p : Tapes (Fin n)} {y g : ℤ} {xs ys : Demand n}

open LateCount.Full
theorem sideMarker {f : FrameOf} {t : ℕ} (s : Split f p t y g xs ys)
    {a : Mark (Fin n)} (m : a ∈ xs++ys) : f.marker p t a.i a.x a.key := by
  rcases List.mem_append.mp m with h|h
  · exact (Band.sided s.before _ h).1.2
  exact (Band.sided s.after _ h).1.2

theorem sideAssigned (k : Fin 3) (e : Split (siblingFrame w i) p (i+1) y g xs ys)
    (s : Finset (Fin n)) (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ s, z a ∈ xs++ys ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner)
    (bounds : ∀ a ∈ s, i+1+(z a).i≤46)
    (stable : ∀ a ∈ s, available k (r a) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧ ∀ a ∈ s, matchesAt k w i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ s, dated (i+1) (r a) (d a) : ℕ) : ℚ) *
        2 / 2048^s.card) := by
  let P := fun a => matchesAt k w i (z a)
  let raw := fun a => (2:ℚ)^(11-(i+1-r a+(z a).i))/2048
  have hit (a : Fin n) (ha : a∈s) :
      probability (fun x => H a x ∧ P a x) ≤ probability (H a) * raw a := by
    have hm := (sideMarker e (marks a ha).1).2.2
    have le := (valid a ha).2.1
    have m := LateCount.Full.releasedPoint k (r:=r a) (bounds a ha)
      (p.pos (z a).key (i+1+(z a).i)) (H a) (stable a ha)
    rw [show i+1+(z a).i-r a=i+1-r a+(z a).i by omega] at m
    exact le_trans (probMono (fun _ h => ⟨h.1,samePoint h.2 hm⟩)) m
  refine le_trans ?_ ((historyHit s s (Subset.refl _) H P raw hit).trans ?_)
  · apply probMono
    exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  simp only [raw,prod_div_distrib,prod_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := sideDated e s z r d inner marks valid site unique
  exact_mod_cast g

theorem sideTransfer (k : Fin 3) (x : Ticket)
    (e : Split (firstFrame k x i) p (i+1) y g xs ys)
    (R U C : Finset (Fin n)) (d₁ : Disjoint U R) (d₂ : Disjoint C (R ∪ U))
    (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs++ys ∧ (z a).key=a)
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
        2 / 2048^R.card) *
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
    have m := sideMarker e (marks a h).1
    exact ⟨m.1,m.2.1,bounds a h⟩
  have first := sideAssigned k (w:=Event.path k x) (i:=i) e R z r d inner H
    (fun a h => marks a (left a h)) valid site unique (fun a h => bounds a (left a h)) stable
  have second := LateCount.Full.offAssignments k i x U z G (fun a h =>
    (unchanged (P:=P) (H:=H) (Finset.disjoint_left.mp d₁ h)).trans (untouched a h))
    (fun a h => shape a (right a h))
  have keep (a : Fin n) (h : a∈C) : J a=H a := by
    have v := Finset.disjoint_left.mp d₂ h
    exact (unchanged (H:=G) (P:=P) (s:=U) (fun hu => v (mem_union_right _ hu))).trans
      (unchanged (H:=H) (P:=P) (s:=R) (fun hr => v (mem_union_left _ hr)))
  have third := LateCount.Full.centerAssignments k (i:=i) x C z J (by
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

end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace GapEdges
open LateCount.Full
variable {k : Fin 3} {n i : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

structure SideDescription (k : Fin 3) (n i : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop)
    (rates : Fin n → ℚ) (T : Finset (Fin n)) (A : Bucket n → Prop) where
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  z : Fin n → Cover.Mark (Fin n)
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  y : ℤ
  g : ℤ
  ys : List (Cover.Mark (Fin n))
  p : Tapes (Fin n)
  xs : List (Cover.Mark (Fin n))
  validCover : Split (firstFrame k x i) p (i+1) y g xs ys
  split : T=R ∪ U ∪ C
  left : Disjoint U R
  right : Disjoint C (R ∪ U)
  marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs++ys ∧ (z a).key=a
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

theorem sideCost (v : SideDescription k n i x H rates T A) :
    probability A ≤ probability (history H) * 2 *
      ∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048) := by
  let g := degreeScale k.val (i+1)
  have one : 1≤g := le_max_left ..
  have nn : 0≤g := by linarith
  have fee := datedPrice i v.R v.U v.C v.left v.right v.r v.d g one
  rw [←v.split] at fee
  have up := sideTransfer k x v.validCover v.R v.U v.C v.left v.right v.z v.r v.d v.inner H
    v.marks v.bounds v.valid v.site v.unique v.stable v.untouched v.center v.stay
  rw [←v.split] at up
  have pos : (0:ℚ) ≤ 2 := by norm_num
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
  dsimp only [g]
  exact le_of_eq (by ring)


end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
