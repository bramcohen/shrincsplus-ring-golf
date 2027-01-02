import Uniform2754HighSourceOrbitExposure
import Uniform2754HighSourceOrbitRouting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
structure Receipt (y : Ticket) where
  u : Joint.Query
  age : u.floorAge=0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  D : Bucket 3 → Demands u C n
  pos : ∀ x a d s e g j b,0 ≤ D x a d s e g j b
  budget : ∀ x,charged u p C (D x)
  cover : ∀ x s b,0 < due s k y i hn hi b x →
    ∃ v,routed s k y i hn hi u x b v ∧ availableRoutes s k y i u C (D x) x b v

theorem receiptAverage (y : Ticket) (R : Receipt k i hn hi y) :
    avg (folded k i hn hi y) ≤ incoming R.u R.p R.C := by
  rw [←balance]
  apply avgMono
  intro x
  exact receipt R.u R.p R.C (R.D x) (R.budget x) x R.age
    (fun s b => due s k y i hn hi b x)
    (fun s b => routeBound s k y i hn hi R.u R.C (R.D x) x b
      (fun a d e g j => R.pos x a d s e g j b) (R.cover x s b))

theorem selectedScore {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (R : ∀ y,Receipt k i hn hi y) (P : Ticket → Joint.Grid)
    (continuations : ∀ y,controlled (R y).u (R y).C (P y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => (n.descFactorial 3:ℚ) * score (R y).u (R y).p (P y)) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (receiptAverage k i hn hi y (R y)).trans
    (calculation _ _ _ _ (R y).nn (continuations y))
#print axioms selectedScore
end

section
section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (k : Fin 3) (y : Ticket) (i : ℕ)
theorem rootBound (d : ℕ) :
    ((Event.path k y).site d).val < Event.width k*2^d := by
  induction d with
  | zero => rw [pow_zero,mul_one];exact (Event.owner k y).isLt
  | succ d ih =>
    rw [Path.follows,pow_succ,←mul_assoc]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by cases (Event.path k y).dir d <;> simp <;> omega)

theorem siblingBound :
    (firstFrame k y i).site.val < Event.width k*2^(i+1) := by
  have h := rootBound k y i
  rw [pow_succ,←mul_assoc]
  unfold firstFrame Sibling
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by cases (Event.path k y).dir i <;> simp <;> omega)

theorem emptyZero (small : Event.width k*2^(i+1)≤1024)
    (x : Ticket) (v : ℤ) (lo : 1024≤v) (hi : v≤1025) :
    ¬marker (firstFrame k y i) k (i+1) 0 v x := by
  have l := (siblingBound k y i).trans_le small
  have r := (rootBound k x (i+1)).trans_le small
  intro h
  unfold marker FrameOf.atSite Geometry.same orient at h
  cases c : (firstFrame k y i).reverse <;> simp [c,size] at h <;> omega

theorem emptyOne (small : Event.width k*2^(i+2)≤1024)
    (x : Ticket) : ¬marker (firstFrame k y i) k (i+1) 1 1025 x := by
  have r := (rootBound k x (i+2)).trans_le small
  have l := siblingBound k y i
  rw [pow_succ _ (i+1),←mul_assoc] at small
  intro h
  unfold marker FrameOf.atSite Geometry.same orient at h
  rw [show i+1+1=i+2 by omega] at h
  have z (v : ℤ) (l : -1023 ≤ v) (m : v ≤ 1023) : v%2049 ≠ (1025:ℤ)%2049 := by omega
  apply z _ _ _ h <;> cases c : (firstFrame k y i).reverse <;> simp [size] <;> omega

def floor (k : Fin 3) (i : ℕ) := 11-(4+k.val)-(i+1)
theorem cutoff (h : floor k i ≠ 0) : Event.width k*2^(i+1)≤1024 := by
  unfold floor at h
  have m : i ≤ 5 := by omega
  fin_cases k <;> interval_cases i <;> first | decide | simp at h

theorem nextCutoff (h : 1 < floor k i) : Event.width k*2^(i+2)≤1024 :=
  cutoff k (i+1) (by unfold floor at *;omega)
#print axioms emptyZero
#print axioms emptyOne
#print axioms cutoff
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
    (y : Ticket) (x : Bucket 3)
theorem allowedShape (s : Shape) (active : 0 < marginal s k y i hn hi x) :
    floor k i ≤ 1 ∧ (s=.full ∨ floor k i=0) := by
  obtain ⟨b,m⟩ := observed s k y i hn hi x active
  have p := fixedInitial s k y i hn hi b x m
  constructor
  · by_contra! h
    exact emptyOne k y i (nextCutoff k i h) (x 1) (p 1)
  by_cases h : floor k i=0
  · exact Or.inr h
  have z := emptyZero k y i (cutoff k i h)
  cases s with
  | left => exact False.elim (z (x 0) 1024 (by decide) (by decide) (p 0))
  | right =>
    have e : right .right (firstFrame k y i) k (i+1) (x 2) := (p 2).1
    exact False.elim (z (x 2) (1024+Geometry.size 0) (by decide) (by decide) e)
  | full => exact Or.inl rfl

theorem emptyLoad (h : 1 < floor k i) : folded k i hn hi y x ≤ 0 := by
  have a (s : Shape) : marginal s k y i hn hi x ≤ 0 :=
    le_of_not_gt fun e => (not_le_of_gt h) (allowedShape k i hn hi y x s e).1
  exact add_nonpos (a .full) (add_nonpos (a .left) (a .right))

theorem fullOnly (h : floor k i≠0) : folded k i hn hi y x ≤ marginal .full k y i hn hi x := by
  have a (s : Shape) (m : s≠.full) : marginal s k y i hn hi x ≤ 0 :=
    le_of_not_gt fun e => h ((allowedShape k i hn hi y x s e).2.resolve_left m)
  exact add_le_of_nonpos_right (add_nonpos (a .left (by decide)) (a .right (by decide)))
#print axioms allowedShape
#print axioms fullOnly
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
structure Realization (y : Ticket) where
  u : Joint.Query
  age : u.floorAge ≠ 0 → floor k i ≠ 0
  p : ℕ → ℚ
  nn : ∀ a,0 ≤ p a
  C : Programs (firstFrame k y i) k (i+1) u
  D : Bucket 3 → Demands u C n
  pos : ∀ x a d s e g j b,0 ≤ D x a d s e g j b
  budget : ∀ x,charged u p C (D x)
  cover : ∀ x s b,0 < due s k y i hn hi b x →
    ∃ v,routed s k y i hn hi u x b v ∧ availableRoutes s k y i u C (D x) x b v

theorem realizedAverage (y : Ticket) (R : Realization k i hn hi y) :
    avg (folded k i hn hi y) ≤ incoming R.u R.p R.C := by
  rw [←balance]
  apply avgMono
  intro x
  by_cases h : R.u.floorAge=0
  · exact receipt R.u R.p R.C (R.D x) (R.budget x) x h
      (fun s b => due s k y i hn hi b x)
      (fun s b => routeBound s k y i hn hi R.u R.C (R.D x) x b
        (fun a d e g j => R.pos x a d s e g j b) (R.cover x s b))

  have eq : disburse R.u R.p R.C x = reserve R.u R.p R.C x .full := by
    unfold disburse fee collect reserve
    simp only [if_neg h,add_zero]
  rw [eq]
  apply le_trans (fullOnly k i hn hi y x (R.age h))
  refine le_trans ?_ (invoiceBound R.u R.p R.C (R.D x) (R.budget x) x .full)
  exact avgMono fun b => routeBound .full k y i hn hi R.u R.C (R.D x) x b
    (fun a d e g j => R.pos x a d .full e g j b) (R.cover x .full b)

include hn hi in
theorem unused {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : 1 < floor k i) :
    occurrenceCost (selectedThree i h hh) k n ≤ 0 := by
  apply le_trans (physicalThree k i hn hi hh lo)
  apply mul_nonpos_of_nonneg_of_nonpos (Load.capPos k)
  rw [←avgConst (A:=Ticket) 0]
  apply avgMono
  intro y
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [←avgConst (A:=Bucket 3) 0]
  exact avgMono fun x => emptyLoad k i hn hi y x early

theorem realizedScore {h : ℕ} (hh : h≤11) (lo : 2≤h)
    (R : ∀ y,Realization k i hn hi y) (P : Ticket → Joint.Grid)
    (continuations : ∀ y,controlled (R y).u (R y).C (P y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => (n.descFactorial 3:ℚ) * score (R y).u (R y).p (P y)) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (realizedAverage k i hn hi y (R y)).trans
    (calculation _ _ _ _ (R y).nn (continuations y))
#print axioms unused
#print axioms realizedScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
