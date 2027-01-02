import Uniform2754OrdinaryHistoryProbeSignedSpecial
import Uniform2754OrdinaryHistoryProbeSeamModel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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
#print axioms chargeOne
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

section
section
section
variable {B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}

structure Reach (R : Finset Point) (hit : Report R → Finset B) where
  common : Finset R
  extra : B → Finset R
  fixed : common.card ≤ 32
  localBound : ∀ q,(extra q).card ≤ 6
  dark : hit none = ∅
  support : ∀ a : Atom R,∀ b ∈ hit (some a),a.1 ∈ common ∨ a.1 ∈ extra b

theorem pointMass (D : ℚ) (s : R) :
    (∑ y : Pattern s.val,model R D (some ⟨s,y⟩))=1/D := by
  simp only [model,sum_const,card_univ,nsmul_eq_mul,Pattern]
  rw [Fintype.card_prod,PhysicalRanks.cardColumn]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [mul_comm (1020:ℚ),mul_div_cancel₀ _ (by positivity)]

variable {hit : Report R → Finset B} (r : Reach R hit)
include r
theorem Reach.compact (S : Finset B) :
    (r.common ∪ S.biUnion r.extra).card ≤ 32+6*S.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add r.fixed ((card_biUnion_le).trans ?_))
  simpa [mul_comm] using (sum_le_sum (s:=S) (fun q _ => r.localBound q))

theorem Reach.cost (hd : 0<D) (cover : R.card ≤ D) (S : Finset B) :
    (∑ x, if ∀ q ∈ S,q ∉ hit x then 0 else model R D x) ≤
       ((32:ℚ)+6*S.card)/D := by
  let T := r.common ∪ S.biUnion r.extra
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [r.dark,notMem_empty,not_false_eq_true,implies_true,if_true,zero_add,add_zero]
  have bound : (∑ s : R, if s ∈ T then 1/D else 0) ≤ ((32:ℚ)+6*S.card)/D := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have e : univ.filter (fun s : R => s ∈ T)=T := by ext;simp
    rw [e,←mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ hd.le
    exact_mod_cast r.compact S
  refine le_trans (sum_le_sum ?_) bound
  intro s _
  by_cases hs : s ∈ T
  · rw [if_pos hs,←pointMass (R:=R) D s]
    apply sum_le_sum
    intro y _
    split
    · exact modelLow hd cover _
    exact le_rfl
  rw [if_neg hs]
  apply sum_nonpos
  intro y _
  have q : ∀ b ∈ S,b ∉ hit (some ⟨s,y⟩) := by
    intro b hb x
    apply hs
    rcases r.support _ b x with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,h⟩)
  rw [if_pos q]
end

section
section
variable {X B : Type} [DecidableEq B] {R : Finset Point} {D : ℚ}
    {p : X → Path} {w : Path} {U : Finset X} {A : Bool → ℚ}
    {hit : Report R → Finset B} {M : ℚ} {n : ℕ}

def table (R : Finset Point) (D M b : ℚ) :=
  Signed.signed none (model R D) M (D*b)

theorem validLift (h : Law p w U A) (hd : 0<D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (cap : A false ≤ M) :
    Signed.Lift none (frequency R p U) (table R D M (A true)) := by
  apply Signed.above none _ (modelMass R D) _ (modelCap h hd front)
  · intro x;unfold frequency;positivity
  rw [freqTotal]
  exact h.mass.trans cap

theorem Reach.good (r : Reach R hit) (hd : 0<D) (cover : R.card ≤ D)
    {b : ℚ} (low : 0 ≤ b) (reserve : (32+6*n)*b ≤ M) :
    Signed.Good hit none n (table R D M b) := by
  refine Signed.goodCap hit none r.dark (modelLow hd cover) (modelMass _ _)
    (mul_nonneg hd.le low) ?_
  intro S hs
  refine le_trans (mul_le_mul_of_nonneg_left (r.cost hd cover S) (mul_nonneg hd.le low)) ?_
  rw [←mul_div_assoc,mul_comm D, mul_right_comm, mul_div_cancel_right₀ _ hd.ne',mul_comm]
  refine le_trans ?_ reserve
  apply mul_le_mul_of_nonneg_right _ low
  gcongr
end

def sites (w : Path) (d : Fin 10) : Finset Site :=
  univ.filter fun y => frontier w d.val y
def edge (s : Site) (l : ℕ) : Finset Site :=
  univ.filter fun y => ∃ j : ℕ,j<l ∧ Geometry.same y.val (2*(s.val:ℤ)+1024+j)
def actors (w : Path) (d : Fin 10) : Finset Site :=
  if d.val<4 then sites w d else if d.val=9 then edge (w.site 44) 3
    else univ.filter fun y => AliasSite y (w.site (36+d.val))

def line (z : ℤ) (l : ℕ) :=
  (range l).image (fun j : ℕ => (⟨((z+j)%2049).toNat,by omega⟩ : Site))

theorem lineMem {y : Site} {z : ℤ} {l : ℕ} (j : ℕ) (hj : j<l)
    (e : Geometry.same y.val (z+j)) : y ∈ line z l := by
  apply mem_image.mpr
  refine ⟨j,mem_range.mpr hj,Fin.ext ?_⟩
  unfold Geometry.same at e
  have := y.isLt
  change ((z+j)%2049).toNat=y.val
  omega

theorem sitesCard (w : Path) (d : Fin 10) : (sites w d).card ≤ 2^d.val+1 := by
  let z := size d.val*(w.site 36).val+1024
  suffices s : sites w d ⊆ line z (2^d.val+1) from
    (card_le_card s).trans (card_image_le.trans (by simp))
  intro y hy
  obtain ⟨b,⟨j,l,u,t⟩,r⟩ := (mem_filter.mp hy).2
  have c : size d.val = ((2^d.val:ℕ):ℤ) := by simp [Geometry.size]
  rcases r with r|r
  · apply lineMem j.toNat (by omega)
    unfold z
    unfold Geometry.same at *
    omega
  apply lineMem (j.toNat+1) (by omega)
  unfold z
  unfold Geometry.same at *
  omega

def count (d : Fin 10) : ℕ := if d.val<4 then 2^d.val+1 else if d.val=9 then 3 else 2
theorem actorsCard (w : Path) (d : Fin 10) : (actors w d).card ≤ count d := by
  unfold actors count
  split
  · exact sitesCard w d
  split
  · have s : edge (w.site 44) 3 ⊆ line (2*(w.site 44).val+1024) 3 := by
      intro y hy
      obtain ⟨j,h,e⟩ := (mem_filter.mp hy).2
      exact lineMem j h e
    exact (card_le_card s).trans (card_image_le.trans (by simp))
  let z : ℤ := (w.site (36+d.val)).val+1024
  have s : (univ.filter fun y => AliasSite y (w.site (36+d.val))) ⊆ line z 2 := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h
    · exact lineMem 0 (by decide) (by simpa [z] using h)
    exact lineMem 1 (by decide) (by unfold z;unfold Geometry.same at *;omega)
  exact (card_le_card s).trans (card_image_le.trans (by simp))

def common (w : Path) := univ.biUnion fun d : Fin 10 => (actors w d).image (fun y => (d,y))
theorem commonBound (w : Path) : (common w).card ≤ 32 := by
  have h : (∑ d : Fin 10,count d) = 32 := by decide +kernel
  rw [←h]
  refine card_biUnion_le.trans (sum_le_sum (fun d _ => card_image_le.trans (actorsCard w d)))
end

def Seen (w a : Path) (z : Point) := frontier w z.1.val z.2 ∧ a.site (36+z.1.val)=z.2
def UsedCommon (w a : Path) := ∃ z ∈ common w,Seen w a z

variable {w a : Path} {d : Fin 10} {y : Site} {t : ℕ}
theorem usedAt (d : Fin 10) (front : frontier w d.val (a.site (36+d.val)))
    (h : a.site (36+d.val) ∈ actors w d) : UsedCommon w a := by
  refine ⟨(d,_),mem_biUnion.mpr ⟨d,mem_univ _,mem_image_of_mem _ h⟩,front,rfl⟩

theorem primary (lo : 36≤t) (up : t≤44) (e : AliasSite (a.site t) (w.site t)) :
    UsedCommon w a := by
  let k : Fin 10 := ⟨t-36,by omega⟩
  have m : 36+k.val=t := by dsimp [k];omega
  have f : frontier w k.val (a.site (36+k.val)) :=
    ⟨_,tapeReach w.site w.dir w.follows 36 k.val,by rw [m];exact e⟩
  apply usedAt k f
  rw [actors]
  split
  · exact mem_filter.mpr ⟨mem_univ _,f⟩
  rw [if_neg (by omega : k.val ≠ 9)]
  exact mem_filter.mpr ⟨mem_univ _,by rw [m];exact e⟩

theorem center (start : a.site 36 ≠ w.site 36) (lo : 36≤t) (up : t≤44)
    (h : a.site t=w.site t) : UsedCommon w a := by
  induction t with
  | zero => omega
  | succ t ih =>
    have l : 36≤t := by
      by_contra! k
      exact start (by rw [show 36=t+1 by omega];exact h)
    by_cases b : a.site t=w.site t
    · exact ih l (by omega) b
    rw [a.follows,w.follows] at h
    exact primary l (by omega) (aliasNeeded b h)

theorem pairPrimary (start : a.site 36 ≠ w.site 36) (lo : 36≤t) (up : t≤44)
    {b : Bool} (p : Pair (a.site t) (step (w.site t) b)) : UsedCommon w a := by
  by_cases h : a.site t=w.site t
  · exact center start lo up h
  apply primary lo up
  rcases p with p|p <;> exact aliasNeeded h p.symm
end

section
variable {w a : Path}

theorem guardBranch (start : a.site 36 ≠ w.site 36)
    {b c : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) c)) :
    UsedCommon w a := by
  have eq : step (a.site 44) (a.dir 44)=a.site 45 := (a.follows 44).symm
  rw [eq] at p
  by_cases e : a.site 45 = step (w.site 44) b
  · exact pairPrimary start (t:=44) (by decide) (by decide)
      ((eq.trans e) ▸ pairStep _ _)
  have v : AliasSite (a.site 45) (step (w.site 44) b) := by
    rcases p with p|p <;> exact aliasNeeded e p.symm
  have u : reaches (w.site 36).val 9 (step (w.site 44) b).val := by
    rw [show 9 = 8+1 by rfl,oneStep]
    exact ⟨_,_,tapeReach w.site w.dir w.follows 36 8,bitNat b,by simp [child,step,Geometry.same]⟩
  apply usedAt (a:=a) (w:=w) (9 : Fin 10) ⟨_,u,v⟩
  change a.site 45 ∈ edge (w.site 44) 3
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have k := bitNat b
  unfold bit at k
  rcases v with v|v
  · refine ⟨b.toNat,by omega,?_⟩
    simp only [step,Geometry.same] at v ⊢
    omega
  refine ⟨b.toNat+1,by omega,?_⟩
  simp only [step,Geometry.same] at v ⊢
  omega

theorem guardUse (start : a.site 36 ≠ w.site 36)
    {g f : GuardWord} {i : Fin 4}
    (h : Masks.supplies (endAt a g) (endAt w f) i) : UsedCommon w a := by
  have branch {b c d : Bool}
      (e : step (step (a.site 44) (a.dir 44)) d = step (step (w.site 44) b) c) :
      UsedCommon w a := guardBranch start (e ▸ pairStep _ _)
  have side {b c : Bool} (e : step (a.site 44) b = step (w.site 44) c) : UsedCommon w a :=
    pairPrimary start (t:=44) (by decide) (by decide) (e ▸ pairStep _ _)
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact branch h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact branch h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact guardBranch start h
end

section
def incoming (x : Site) (b : Bool) : Site := ⟨(x.val+1024+b.toNat)%2049,by omega⟩
def trace : List Bool → ℕ → Site → ℕ → Site
  | [],_,x,_ => x
  | b::ys,t,x,i => if t=i then incoming x b else trace ys (t+1) (step x b) i

theorem alternate {x y : Site} {b : Bool} (ne : y≠x) (p : Pair y (step x b)) :
    y=incoming x b ∧ AliasSite y x := by
  obtain ⟨c,q⟩ : ∃ c, step y c = step x b := by
    rcases p with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩
  have k : c ≠ b := by intro e;subst c;exact ne (singleStep q)
  refine ⟨Fin.ext ?_,aliasNeeded ne q⟩
  have v : Geometry.same y.val ((x.val:ℤ)+1024+b.toNat) := by
    apply (otherParent (bitNat b)).mp
    rw [show 1-(b.toNat:ℤ) = c.toNat by cases c <;> cases b <;> simp_all]
    exact eqChild _ _ _ _ q
  unfold Geometry.same at v
  change y.val=(x.val+1024+b.toNat)%2049
  omega

variable {a w : Path} {t : ℕ} {x : Site}
theorem branchStep {b : Bool} (lo : 36≤t)
    (r : reaches (w.site 36).val (t-36) x.val) :
    reaches (w.site 36).val (t+1-36) (step x b).val := by
  rw [show t+1-36=t-36+1 by omega,oneStep]
  exact ⟨_,_,r,bitNat b,by simp [child,step,Geometry.same]⟩

theorem branchTrigger (ys : List Bool) (lo : 36≤t)
    (r : reaches (w.site 36).val (t-36) x.val)
    (miss : a.site t≠x) (hit : branchHit (unitTape a) () ys t x) :
    ∃ i, t ≤ i ∧ i < t+ys.length ∧ frontier w (i-36) (a.site i) ∧
      a.site i=trace ys t x i := by
  induction ys generalizing t x with
  | nil => exact False.elim hit
  | cons b ys ih =>
    by_cases p : Pair (a.site t) (step x b)
    · obtain ⟨e,g⟩ := alternate miss p
      exact ⟨t,le_rfl,by simp,⟨_,r,g⟩,by simpa [trace] using e⟩
    have k : a.site (t+1) ≠ step x b := by
      intro e
      rw [a.follows] at e
      exact p (e ▸ pairStep _ _)
    rw [branchHit] at hit
    obtain ⟨i,l,u,f,e⟩ := ih (by omega) (branchStep lo r) k (hit.resolve_left p)
    exact ⟨i,by omega,by rw [List.length_cons];omega,f,by simpa [trace,show t≠i by omega] using e⟩
end

def tick (k : Fin 6) : Fin 10 := ⟨4+k.val,by omega⟩
def extra (w : Path) : Probe → Finset Point
  | .later t ys => univ.image fun k : Fin 6 =>
    (tick k,trace ys (t+1) (Sibling w t) (36+(tick k).val))
  | _ => ∅

theorem extraBound (w : Path) (q : Probe) : (extra w q).card ≤ 6 := by
  cases q <;> simp only [extra] <;> first | exact card_image_le.trans (by simp) | simp

def Possible (w a : Path) : Probe → Prop
  | .later t ys => 36 ≤ t ∧ t < 44 ∧ ys.length = 45-t ∧
      (Pair (a.site t) (Sibling w t) ∨ branchHit (unitTape a) () ys (t+1) (Sibling w t))
  | .last i => ∃ g f,Masks.supplies (endAt a g) (endAt w f) i
  | _ => False

theorem triggered {w a : Path} (start : a.site 36≠w.site 36) {q : Probe}
    (h : Possible w a q) : UsedCommon w a ∨ ∃ z ∈ extra w q,Seen w a z := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    obtain ⟨g,f,e⟩ := h
    exact Or.inl (guardUse start e)
  | later t ys =>
    obtain ⟨lo,up,len,p⟩ := h
    by_cases c : Pair (a.site t) (Sibling w t)
    · exact Or.inl (pairPrimary start lo up.le c)
    have miss : a.site (t+1) ≠ Sibling w t := by
      intro e
      rw [a.follows] at e
      exact c (e ▸ pairStep _ _)
    have z := tapeReach w.site w.dir w.follows 36 (t-36)
    rw [Nat.add_sub_of_le lo] at z
    obtain ⟨i,l,u,f,h⟩ := branchTrigger ys (by omega) (branchStep lo z) miss (p.resolve_left c)
    have high : i < 46 := by omega
    by_cases g : i<40
    · let d : Fin 10 := ⟨i-36,by omega⟩
      have r : frontier w d.val (a.site (36+d.val)) := by
        change frontier w (i-36) (a.site (36+(i-36)))
        rw [show 36+(i-36)=i by omega]
        exact f
      left
      apply usedAt d r
      rw [actors,if_pos (by dsimp [d];omega : d.val<4)]
      exact mem_filter.mpr ⟨mem_univ _,r⟩
    let k : Fin 6 := ⟨i-40,by omega⟩
    right
    refine ⟨_,mem_image_of_mem _ (mem_univ k),?_⟩
    change frontier w (tick k).val (trace ys (t+1) (Sibling w t) (36+(tick k).val)) ∧
      a.site (36+(tick k).val) = trace ys (t+1) (Sibling w t) (36+(tick k).val)
    rw [show 36+(tick k).val=i by dsimp [tick,k];omega,
      show (tick k).val=i-36 by dsimp [tick,k];omega,Sibling,←h]
    exact ⟨f,rfl⟩
end

section
def entire (w : Path) := univ.filter fun z : Point => frontier w z.1.val z.2

theorem entireFront (w : Path) : ∀ s ∈ entire w,frontier w s.1.val s.2 :=
  fun _ hs => (mem_filter.mp hs).2

theorem entireBound (w : Path) : (entire w).card ≤ 1033 := by
  have h : (∑ d : Fin 10,(2^d.val+1)) = (1033:ℕ) := by decide +kernel
  let f := fun d : Fin 10 => (sites w d).image fun y => (d,y)
  have s : entire w ⊆ univ.biUnion f := by
    rintro ⟨d,y⟩ hy
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hy).2⟩)⟩
  rw [←h]
  exact (card_le_card s).trans (card_biUnion_le.trans
    (sum_le_sum fun d _ => card_image_le.trans (sitesCard w d)))

variable {a w : Path} {c : PhysicalRanks.Column} {q : Probe}
theorem Seen.same {u v : Point} (e : Seen w a u) (f : Seen w a v) : u=v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change frontier w i.val x ∧ a.site (36+i.val)=x at e
  change frontier w j.val y ∧ a.site (36+j.val)=y at f
  obtain ⟨e,rfl⟩ := e
  obtain ⟨f,rfl⟩ := f
  have h : i=j := Fin.ext (unique e f (by omega) (by omega))
  subst j;rfl

theorem reportSeen (start : (completePath a c).site 36 ≠ w.site 36)
    (ok : Possible w (completePath a c) q) :
    ∃ r : Atom (entire w),report (entire w) a c = some r ∧
      (r.1.val ∈ common w ∨ r.1.val ∈ extra w q) := by
  obtain ⟨z,h,e⟩ : ∃ z, (z ∈ common w ∨ z ∈ extra w q) ∧ Seen w (completePath a c) z := by
    rcases triggered start ok with ⟨z,h,g⟩|⟨z,h,g⟩
    · exact ⟨z,Or.inl h,g⟩
    exact ⟨z,Or.inr h,g⟩
  have sel : ∃ r : entire w,selectedSite a c r.val := by
    refine ⟨⟨z,mem_filter.mpr ⟨mem_univ _,e.1⟩⟩,?_⟩
    exact (extSite a c (t:=36+z.1.val) (by omega)).symm.trans e.2
  have f : Seen w (completePath a c) sel.choose.val :=
    ⟨entireFront w _ sel.choose.property,(extSite a c (by omega)).trans sel.choose_spec⟩
  rw [report,dif_pos sel]
  refine ⟨_,rfl,?_⟩
  simpa only [f.same e] using h
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def pick (R S : Finset Point) := univ.filter fun x : R => x.val ∈ S
theorem pickBound (R S : Finset Point) : (pick R S).card ≤ S.card := by
  have sub : (pick R S).image Subtype.val ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have h := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at h
  exact h

def Fits (w : Path) (hit : Report (entire w) → Finset Probe) :=
  ∀ x,∀ q ∈ hit x,∃ a c, (completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x ∧ Possible w (completePath a c) q

variable {w : Path} {hit : Report (entire w) → Finset Probe}
def scope (e : Fits w hit) : Reach (entire w) hit where
  common := pick (entire w) (common w)
  extra := fun q => pick (entire w) (extra w q)
  fixed := (pickBound _ _).trans (commonBound w)
  localBound q := (pickBound _ _).trans (extraBound w q)
  dark := by
    apply eq_empty_of_forall_notMem
    intro q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r,g,_⟩ := reportSeen start v
    rw [g] at p
    contradiction
  support := by
    intro r q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r',g,t⟩ := reportSeen start v
    have := Option.some.inj (g.symm.trans p)
    subst r'
    rcases t with t|t
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,t⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,t⟩)

theorem signedOK (e : Fits w hit) {n : ℕ} {b M : ℚ} (low : 0 ≤ b)
    (reserve : (32+6*n)*b ≤ M) :
    Signed.Good hit none n (table (entire w) 1033 M b) :=
  (scope e).good (by norm_num) (by exact_mod_cast entireBound w) low reserve
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
