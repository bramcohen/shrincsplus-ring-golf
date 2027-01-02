import Uniform2754OrdinaryHistoryProbeSignedMask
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
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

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

end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
