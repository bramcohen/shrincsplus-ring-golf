import Uniform2754OrdinaryHistoryProbeSeamBasic
import Uniform2754OrdinaryHistoryProbeSeamDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

def square (w : Path) : FrameOf := ⟨w.site 36,false⟩
variable {a w : Path} {n m : ℕ}
theorem identify (e : frontier w n (a.site (36+n))) :
    ∃ x,(square w).marker (unitTape a) 36 n x () := by
  obtain ⟨b,⟨x,l,h,r⟩,v⟩ := e
  have dot (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ size n)
      (p : Geometry.same ((a.site (36+n)).val:ℤ) (size n*(w.site 36).val + (1024 + z))) :
      (square w).marker (unitTape a) 36 n z () := by
    refine ⟨lo,hi,?_⟩
    change Geometry.same (orient false (w.site 36).val (a.site (36+n)).val n) (1024+z)
    simp only [Geometry.same,orient,Bool.false_eq_true,if_false] at *
    omega
  rcases v with v|v
  · refine ⟨x,dot x l h.le ?_⟩
    unfold Geometry.same at *
    omega
  refine ⟨x+1,dot _ (by omega) (by omega) ?_⟩
  unfold Geometry.same at *
  omega

theorem unique (e : frontier w n (a.site (36+n))) (g : frontier w m (a.site (36+m)))
    (lo : n ≤ 9) (hi : m ≤ 9) : n=m := by
  obtain ⟨x,h⟩ := identify e
  obtain ⟨y,k⟩ := identify g
  exact (FrameOf.oneMark h k lo hi).1

theorem noCenter (e : frontier w n (a.site (36+n))) (lo : n ≤ 9) :
    a.site 36 ≠ w.site 36 := by
  intro h
  obtain ⟨b,⟨z,lz,uz,ez⟩,hy⟩ := e
  obtain ⟨i,li,ui,ei⟩ := tapeReach a.site a.dir a.follows 36 n
  rw [h] at ei
  have b := size_mono lo
  change _ ≤ 512 at b
  apply aliasSeparated hy (z:=i-z) _ (by omega) (by omega)
  unfold Geometry.same at *
  omega

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {X : Type} {p : X → Path} {w : Path} {U T : Finset X}
  {A : Bool → ℚ} {n : ℕ} {y : Site}

def tailBits (a : Path) (n : ℕ) : Fin (8-n) → Bool := fun i => a.dir (36+n+i.val)

theorem columnCap (h : Law p w U A) (front : frontier w n y) (b : Fin (8-n) → Bool)
    (c : PhysicalRanks.Column) (sub : T ⊆ U)
    (hit : ∀ x ∈ T,extendedSite (p x) c (36+n)=y ∧ tailBits (p x) n=b) :
    (T.card:ℚ) ≤ A true / 2^(8-n) := by
  rw [le_div_iff₀ (by positivity)]
  rcases T.eq_empty_or_nonempty with e|⟨v,hv⟩
  · rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact h.base.low _
  by_cases k : n≤8
  · have same : ∀ a ∈ T,(p a).site (36+n)=y := by
      intro a ha
      simpa only [extendedSite,if_pos (by omega : 36+n≤44)] using (hit a ha).1
    rw [show 8-n=44-(36+n) by omega]
    apply h.point n k y (Or.inr front) T sub ⟨v,hv⟩ same T (Subset.refl _)
    intro a ha a' ha'
    refine ⟨rfl,?_⟩
    intro i li ui
    let j : Fin (8-n) := ⟨i-(36+n),by omega⟩
    have e := congrFun ((hit a ha).2.trans (hit a' ha').2.symm) j
    simpa only [tailBits,j,Nat.add_sub_of_le li] using e
  have same : ∀ a ∈ T,(p a).site (36+8)=(p v).site 44 := by
    intro a ha
    have e := (hit a ha).1.trans (hit v hv).1.symm
    simp only [extendedSite,if_neg (by omega : ¬36+n≤44)] at e
    exact singleStep e
  rw [show 8-n=0 by omega,pow_zero,mul_one]
  exact sparseCount (h.point 8 le_rfl _ (Or.inl rfl) _ sub ⟨v,hv⟩ same)
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

abbrev Point := Fin 10 × Site
abbrev Pattern (p : Point) := PhysicalRanks.Column × (Fin (8-p.1.val) → Bool)
abbrev Atom (R : Finset Point) := Σ x : R,Pattern x.val
abbrev Report (R : Finset Point) := Option (Atom R)
def selectedSite (a : Path) (c : PhysicalRanks.Column) (r : Point) :=
  extendedSite a c (36+r.1.val)=r.2

def report (R : Finset Point) (a : Path) (c : PhysicalRanks.Column) : Report R :=
  if h : ∃ x : R,selectedSite a c x.val then
     some ⟨h.choose,c,tailBits a h.choose.val.1.val⟩ else none

variable {R : Finset Point} {a : Path} {c : PhysicalRanks.Column} {r : Atom R}

theorem active (e : report R a c = some r) :
    selectedSite a c r.1.val ∧ c=r.2.1 ∧ tailBits a r.1.val.1.val=r.2.2 := by
  unfold report at e
  split at e
  · rename_i h
    apply Option.some.inj at e
    subst r
    exact ⟨h.choose_spec,rfl,rfl⟩
  contradiction

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}

def frequency (R : Finset Point) (p : X → Path) (U : Finset X) (x : Report R) : ℚ :=
  (((U ×ˢ (univ : Finset PhysicalRanks.Column)).filter fun q =>
    report R (p q.1) q.2=x).card:ℚ)/1020

theorem freqCap (h : Law p w U A)
    (front : frontier w r.1.val.1.val r.1.val.2) :
    frequency R p U (some r) ≤ A true / (2^(8-r.1.val.1.val) * 1020) := by
  let B := U.filter fun x => selectedSite (p x) r.2.1 r.1.val ∧
    tailBits (p x) r.1.val.1.val=r.2.2
  have sub : ((U ×ˢ (univ : Finset PhysicalRanks.Column)).filter fun q =>
      report R (p q.1) q.2=some r) ⊆ B ×ˢ {r.2.1} := by
    rintro ⟨x,c⟩ hx
    obtain ⟨l,t⟩ := mem_filter.mp hx
    obtain ⟨e,g,f⟩ := active t
    change c = r.2.1 at g
    subst c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp l).1,e,f⟩,mem_singleton_self _⟩
  have k (x y : ℚ) : x / (y * 1020) = x / y / 1020 := by ring
  rw [frequency,k]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have b := card_le_card sub
  rw [card_product,card_singleton,mul_one] at b
  exact (Nat.cast_le.mpr b).trans (columnCap h front r.2.2 r.2.1
    (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2))
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}
  {R : Finset Point} {D : ℚ}

def model (R : Finset Point) (D : ℚ) : Report R → ℚ
  | none => 1 - R.card/D
  | some r => (1/D)/(2^(8-r.1.val.1.val) * 1020)

theorem modelLow (h : 0<D) (cover : R.card ≤ D) (x : Report R) : 0 ≤ model R D x := by
  cases x with
  | none =>
    rw [model]
    exact sub_nonneg.mpr ((div_le_iff₀ h).mpr (by simpa using cover))
  | some x => rw [model];positivity

theorem modelMass (R : Finset Point) (D : ℚ) : (∑ x,model R D x) = 1 := by
  have sumAt (s : R) : (∑ y : Pattern s.val,model R D (some ⟨s,y⟩))=1/D := by
    simp only [model,sum_const,card_univ,nsmul_eq_mul,Pattern]
    rw [Fintype.card_prod,PhysicalRanks.cardColumn]
    simp only [
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_comm (1020:ℚ),mul_div_cancel₀ _ (by positivity)]
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp_rw [sumAt]
  rw [model,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

theorem freqTotal (R : Finset Point) (p : X → Path) (U : Finset X) :
    (∑ x,frequency R p U x) = (U.card:ℚ) := by
  simp only [frequency,←sum_div,←sum_boole]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,nsmul_eq_mul,mul_one]
  rw [card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem modelCap (h : Law p w U A) (hd : 0<D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (x : Report R) (hx : x ≠ none) :
    frequency R p U x ≤ (D * A true) * model R D x := by
  obtain _|r := x
  · contradiction
  refine (freqCap (r:=r) h (front _ r.1.property)).trans (le_of_eq ?_)
  rw [model,←mul_div_assoc,←mul_div_assoc,mul_one,mul_comm D,mul_div_cancel_right₀ _ hd.ne']

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Sparse (oneBill)
variable {I X : Type} [Fintype I] {p : X → Path} {w : Path} {U : I → Finset X}
  {A : I → Bool → ℚ} {R : Finset Point} {D : ℚ}

/-- Every owner but one uses a nonnegative mixture. The additional owner
    can use any nonnegative tariffs, even if D times its active rate exceeds
    its total charge. -/
theorem chargeOne (h : ∀ i,Law p w (U i) (A i))
    {V : Finset X} {B : Bool → ℚ} (v : Law p w V B)
    (hd : 0<D) (cover : R.card ≤ D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (M : I → ℚ) (mass : ∀ i,A i false ≤ M i) (enough : ∀ i,D*A i true ≤ M i)
    (fee : Report R → (I → Report R) → ℚ)
    (f0 : ∀ x a,0 ≤ fee x a)
    (growth : ∀ q x y,(∀ i,x i = none ∨ x i = y i) → fee q x ≤ fee q y)
    (more : ∀ x a,fee none a ≤ fee x a) :
    (∑ x,frequency R p V x * ∑ y,fee x y * ∏ i,frequency R p (U i) (y i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,
      oneBill none (model R D) (B false) (D*B true) fee a *
      ∏ i,Sparse.chooseP (D*A i true/M i) (a i) := by
  let z := fun i => D*A i true/M i
  have m0 (i : I) : 0 ≤ M i := ((h i).base.low false).trans (mass i)
  have a0 (i : I) : 0 ≤ D*A i true := mul_nonneg hd.le ((h i).base.low true)
  have z0 (i : I) : 0 ≤ z i := div_nonneg (a0 i) (m0 i)
  have z1 (i : I) : z i ≤ 1 := by
    by_cases e : M i=0
    · simp [z,e]
    exact (div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm e))).mpr (by simpa using enough i)
  have eq (i : I) : M i * z i = D*A i true := by
    by_cases e : M i=0
    · rw [e,zero_mul]
      exact le_antisymm (a0 i) ((enough i).trans e.le)
    exact mul_div_cancel₀ _ e
  refine Sparse.oneMore none (model R D) z M (fun i => frequency R p (U i)) fee
    (modelLow hd cover) (modelMass _ _) z0 z1 ?_ ?_ ?_ f0 growth
    (frequency R p V) (B false) (D*B true) ?_ ?_ (modelCap v hd front) more
  · intro i x
    unfold frequency
    positivity
  · intro i
    rw [freqTotal]
    exact (h i).mass.trans (mass i)
  · intro i x hx
    rw [←mul_assoc,eq]
    exact modelCap (h i) hd front x hx
  · intro x
    unfold frequency
    positivity
  rw [freqTotal]
  exact v.mass
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
