import Uniform2754ImagesStateAPI
import Uniform2754CallsDraw
import Uniform2754CallsSharpPackets

/-! Exact frame masses from the two weighted coordinates. The reuse
events count a single suffix, with all lower coordinates unrestricted. -/
namespace Uniform2754.Calls.Digest
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (Place X)
open Alt131 (npos)
open Uniform2754.Signing (acceptance wt numer)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

def tier (m : ℕ) : Width := if m = 745 then .w16 else if m = 820 then .w32 else .w64
def width (s : Place) := tier (rawMass s)

theorem total : mass (fun _ => True) = denom := by
  simp only [mass,if_true]
  rw [Alias29.raw_total]
  decide +kernel

theorem width_mass (w : Width) :
    mass (fun s => width s = w) = npos (Retry.widthIndex w) * numer (Retry.widthIndex w) := by
  let f (m : ℕ) := if tier m = w then m else 0
  have e : mass (fun s => width s = w) =
      512 * (512 * ∑ y : Fin 412, ∑ x : Fin 992, f (multiplicity x y)) := by
    have c : mass (fun s => width s = w) = ∑ s : Place, f (rawMass s) := by
      refine sum_congr rfl fun s _ => ?_
      by_cases h : tier (rawMass s) = w <;> simp [f,width,h]
    rw [c]
    simp only [Place,S0,S1,S2,S3,rawMass,Fintype.sum_prod_type_right,
      sum_const,card_univ,smul_eq_mul,X,Fintype.card_fin,← mul_sum]
  rw [e,Alias29.rectangle_sum]
  unfold f
  cases w <;> decide +kernel

theorem last_mass (y : S3) : mass (fun s => s.2.2.2 = y) =
    512 * (512 * (if y.val < 312 then 741440 else 813696)) := by
  have h : (∑ x : Fin 992, multiplicity x y) =
      if y.val < 312 then 741440 else 813696 := by
    refine (Alias29.row_sum id y).trans ?_
    split <;> decide
  rw [← h]
  simp only [mass,Place,S0,S1,S2,S3,rawMass,Fintype.sum_prod_type]
  simp [X,← mul_sum]

theorem suffix_mass (p : S1 X) : mass (fun s => s.2 = p) =
    512 * multiplicity p.1 p.2.2 := by
  let g (y : S1 X) := if y = p then multiplicity y.1 y.2.2 else 0
  have c : mass (fun s => s.2 = p) = ∑ s : Place, g s.2 := by
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s.2 = p <;> simp [g,rawMass,h]
  rw [c,Fintype.sum_prod_type]
  simp [g,X]

variable (mark : Mark)

theorem accepted : pr (selected mark (fun _ => True)) = (acceptance : ℝ) := by
  rw [law,total,mul_div_cancel_right₀ _ (by decide +kernel : (denom : ℚ) ≠ 0)]

theorem width_law (w : Width) : pr (selected mark (fun s => width s = w)) =
    ((acceptance * wt (Retry.widthIndex w) : ℚ) : ℝ) := by
  rw [law,width_mass,mul_div_assoc]
  unfold denom Signing.wt
  simp only [Nat.cast_mul,Nat.cast_ofNat]

#print axioms accepted
#print axioms width_law
#print axioms last_mass
#print axioms suffix_mass
end
end Uniform2754.Calls.Digest

/-! A failed attempt marks its P1 suffix old. Failure at level two
or three also blocks the corresponding upper suffix. -/
namespace Uniform2754.Calls.Digest
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (Answer Place X)
open Uniform2754.Signing (acceptance)
open Alt131 (Z1 Z3)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000

inductive Stage where
  | owner | first | second | third
  deriving DecidableEq

structure Failure where
  place : Place
  stage : Stage

def excludes (f : Failure) (s : Place) : Prop :=
  match f.stage with
  | .second => s.2.2 = f.place.2.2
  | .third => s.2.2.2 = f.place.2.2.2
  | _ => False

def blocked (fs : List Failure) (s : Place) := ∃ f ∈ fs, excludes f s
def used (fs : List Failure) (s : Place) := ∃ f ∈ fs, s.2 = f.place.2

theorem excludes_last {f s} (h : excludes f s) : s.2.2.2 = f.place.2.2.2 := by
  unfold excludes at h
  split at h
  · exact congrArg Prod.snd h
  · exact h
  · contradiction

theorem eligible {fs : List Failure} {s : Place} (h : ¬ blocked fs s)
    {f : Failure} (hf : f ∈ fs) :
    (f.stage = .second → s.2.2 ≠ f.place.2.2) ∧
    (f.stage = .third → s.2.2.2 ≠ f.place.2.2.2) := by
  constructor <;> intro e a <;> exact h ⟨f,hf,by simpa [excludes,e] using a⟩

theorem clean {fs : List Failure} {s : Place} (h : ¬ used fs s)
    {f : Failure} (hf : f ∈ fs) : s.2 ≠ f.place.2 ∧ s ≠ f.place :=
  ⟨fun e => h ⟨f,hf,e⟩,fun e => h ⟨f,hf,congrArg Prod.snd e⟩⟩

variable (mark : Mark)

theorem last_le (y : S3) : pr (selected mark (fun s => s.2.2.2 = y)) ≤
    ((acceptance * (6 / Z3) : ℚ) : ℝ) := by
  rw [law,last_mass]
  apply Rat.cast_le.mpr
  split <;> decide +kernel

theorem suffix_le (p : S1 X) : pr (selected mark (fun s => s.2 = p)) ≤
    ((acceptance * (6 / Z3) * (6 / Z1) / 512 : ℚ) : ℝ) := by
  rw [law,suffix_mass]
  apply Rat.cast_le.mpr
  unfold Alias29.multiplicity
  split_ifs <;> decide +kernel

theorem union (fs : List Failure) (P : Failure → Place → Prop) (b : ℝ)
    (h : ∀ f, pr (selected mark (P f)) ≤ b) :
    pr (selected mark (fun s => ∃ f ∈ fs, P f s)) ≤ fs.length * b := by
  let event (i : Fin fs.length) := selected mark (P (fs.get i))
  refine (pr_mono (Q:=fun a => ∃ i ∈ univ, event i a) ?_).trans ?_
  · rintro a ⟨s,e,f,hf,g⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact ⟨i,mem_univ _,s,e,g⟩
  · simpa only [card_univ,Fintype.card_fin] using
      pr_exists univ event b (fun _ _ => h _)

theorem blocked_le (fs : List Failure) : pr (selected mark (blocked fs)) ≤
    ((acceptance * (fs.length * (6 / Z3)) : ℚ) : ℝ) := by
  have h (f : Failure) : pr (selected mark (excludes f)) ≤
      ((acceptance * (6 / Z3) : ℚ) : ℝ) := by
    refine (pr_mono ?_).trans (last_le mark f.place.2.2.2)
    rintro a ⟨s,e,hs⟩
    exact ⟨s,e,excludes_last hs⟩
  refine (union mark fs excludes _ h).trans_eq ?_
  push_cast
  ring

theorem used_le (fs : List Failure) : pr (selected mark (used fs)) ≤
    ((acceptance * (fs.length * (6 / Z3) * (6 / Z1) / 512) : ℚ) : ℝ) := by
  refine (union mark fs (fun f s => s.2 = f.place.2) _
    (fun f => suffix_le mark f.place.2)).trans_eq ?_
  push_cast
  ring

#print axioms eligible
#print axioms clean
#print axioms blocked_le
#print axioms used_le
end
end Uniform2754.Calls.Digest

/-! Classify a signing frame. Only accepted, unmasked attempts change
the failure history. -/
namespace Uniform2754.Calls.Digest
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Signing (acceptance wt)
open Alt131 (Z1 Z3)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

inductive Mode where
  | skip
  | fresh (w : Width)
  | old
  deriving DecidableEq

def route (fs : List Failure) : Option Place → Mode
  | none => .skip
  | some s =>
    if blocked fs s then .skip else
    if used fs s then .old else .fresh (width s)

variable (mark : Mark) (fs : List Failure)
def mode (a : Answer) := route fs (pick mark a)

theorem skip_cases (a : Answer) : mode mark fs a = .skip ↔
    ¬ selected mark (fun _ => True) a ∨ selected mark (blocked fs) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

theorem new_cases (a : Answer) (w : Width) : mode mark fs a = .fresh w ↔
    selected mark (fun s => ¬ blocked fs s ∧ ¬ used fs s ∧ width s = w) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

theorem old_cases (a : Answer) : mode mark fs a = .old ↔
    selected mark (fun s => ¬ blocked fs s ∧ used fs s) a := by
  unfold mode selected
  cases pick mark a with
  | none => simp [route]
  | some s => by_cases h : blocked fs s <;> by_cases k : used fs s <;> simp [route,h,k]

theorem skipped : pr (fun a => mode mark fs a = .skip) ≤ (Retry.skipMass fs.length : ℝ) := by
  have neg (P : Answer → Prop) : pr (fun a => ¬P a) = 1 - pr P := by
    rw [eq_sub_iff_add_eq,pr,pr,←expect_add_distrib]
    calc
      _ = 𝔼 _ : Answer, (1 : ℝ) := by
        refine expect_congr rfl fun a _ => ?_
        by_cases e : P a <;> simp [e]
      _ = 1 := by simp
  rw [pr_congr (skip_cases mark fs)]
  refine (pr_or _ _).trans ?_
  rw [neg,accepted,Retry.skipMass,Rat.cast_add,Rat.cast_sub,Rat.cast_one]
  exact add_le_add le_rfl (blocked_le mark fs)

theorem fresh (w : Width) : pr (fun a => mode mark fs a = .fresh w) ≤
    ((acceptance * wt (Retry.widthIndex w) : ℚ) : ℝ) := by
  rw [←width_law mark w]
  refine pr_mono fun a h => ?_
  obtain ⟨s,e,_,_,hw⟩ := (new_cases mark fs a w).mp h
  exact ⟨s,e,hw⟩

theorem old : pr (fun a => mode mark fs a = .old) ≤
    ((acceptance * (fs.length * (6 / Z3) * (6 / Z1) / 512) : ℚ) : ℝ) := by
  refine (pr_mono ?_).trans (used_le mark fs)
  intro a h
  obtain ⟨s,e,_,hu⟩ := (old_cases mark fs a).mp h
  exact ⟨s,e,hu⟩

#print axioms skipped
#print axioms fresh
#print axioms old
end
end Uniform2754.Calls.Digest

/-! From per-answer attempt costs to the frame law. The attempt may use
all fields of the original answer. It need not depend just on the width. -/
namespace Uniform2754.Calls.Digest
open Alias29.U2754.Digest (Answer)
open Retry (Frame Attempt)
open Sharp (U)
open Uniform2754.Signing (z reused)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

structure Plan (H Ω : Type) where
  mark : Mark
  past : List Failure
  skip : Answer → H
  play : Answer → Ω → Attempt H

namespace Plan
variable (p : Plan H Ω)

def frame (a : Answer × Ω) : Frame H :=
  match mode p.mark p.past a.1 with
  | .skip => .skip (p.skip a.1)
  | .fresh w => .fresh w (p.play a.1 a.2)
  | .old => .old (p.play a.1 a.2)

def cost (u : ℚ) (a : Answer) := 𝔼 x, (p.play a x).pay (fun _ => u)

structure Budget (u : ℚ) : Prop where
  fresh : ∀ a w, mode p.mark p.past a = .fresh w → p.cost u a ≤ (Sharp.charge w u : ℝ)
  old : ∀ a, mode p.mark p.past a = .old → p.cost u a ≤ ((z 15 * reused u : ℚ) : ℝ)

theorem skip_eq : (𝔼 a, (p.frame a).skipped) = pr (fun a => mode p.mark p.past a = .skip) := by
  rw [ex_prod,pr]
  apply expect_congr rfl
  intro a _
  cases e : mode p.mark p.past a <;> simp [frame,e,Frame.skipped]

omit [Nonempty Ω] in
private theorem avg (u : ℚ) (kind : Mode) (g : Frame H → ℝ) (b : ℝ)
    (law : ∀ a x, g (p.frame (a,x)) =
      if mode p.mark p.past a = kind then (p.play a x).pay (fun _ => u) else 0)
    (h : ∀ a, mode p.mark p.past a = kind → p.cost u a ≤ b) :
    (𝔼 a, g (p.frame a)) ≤ pr (fun a => mode p.mark p.past a = kind) * b := by
  rw [ex_prod,pr,expect_mul]
  refine expect_le_expect fun a _ => ?_
  by_cases e : mode p.mark p.past a = kind
  · simpa only [law,if_pos e,one_mul,cost] using h a e
  · simp [law,e]

private theorem signs (j : ℕ) (hj : j < 26) :
    (∀ w, 0 ≤ Sharp.charge w (U (j+1))) ∧ 0 ≤ z 15 * reused (U (j+1)) := by
  constructor
  · intro w
    cases w <;> revert j <;> decide +kernel
  · revert j
    decide +kernel

theorem law {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (h : p.Budget (U (j+1))) : Sharp.Law p.frame j := by
  subst j
  constructor
  · rw [skip_eq]
    exact skipped p.mark p.past
  · intro w
    refine (p.avg (U (p.past.length+1)) (.fresh w)
      (fun y => y.newCost w (U (p.past.length+1))) _ ?_ (fun a => h.fresh a w)).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.newCost]
    · rw [Sharp.freshBill,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (fresh p.mark p.past w)
        (Rat.cast_nonneg.mpr ((signs _ hj).1 w))
  · refine (p.avg (U (p.past.length+1)) .old
      (fun y => y.oldCost (U (p.past.length+1))) _ ?_ h.old).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.oldCost]
    · conv_rhs => rw [Retry.oldBill,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (old p.mark p.past)
        (Rat.cast_nonneg.mpr (signs _ hj).2)

#print axioms law
end Plan
end
end Uniform2754.Calls.Digest

/-! Reduce the frame obligations to the costs after the owner visit.
Condition on the complete frame answer. The current search position
may depend on this answer, and its lower inputs on earlier reads. -/
namespace Uniform2754.Calls.Digest
open Alias29.U2754.Digest (Answer)
open Retry (Frame Attempt)
open Uniform2754.Signing (z zC zT Sr f sib reused)
open Wire (Table Unread Bases payment)
open Wire.Opening (statefulVisit statefulFail)
open Sharp (U allowance)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 800000

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

def afterOld (u : ℚ) :=
  zC 1 * (Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u+sib 1*u)+sib 0*u

namespace Plan
variable (p : Plan H (Table × Ω))

def perTable (a : Answer) (u : ℚ) (t : Table) :=
  𝔼 y, (p.play a (t,y)).pay (fun _ => u)

def Start (a : Answer) (w : Width) (u : ℚ) :=
  ∃ (q : Wire.Place) (x : Table → Bases) (r : Table → Request)
      (extra : Table → ℕ) (s : ℝ),
    Unread w q x ∧ Unread w q r ∧ (∀ t, extra t ≤ allowance) ∧
    0 ≤ s ∧ s ≤ (upperStages u : ℝ) ∧
    ∀ t, p.perTable a u t ≤
      payment (statefulVisit w q x r t) (extra t) (statefulFail w q x r t) s u

def Repeat (a : Answer) (u : ℚ) :=
  ∃ (w : Width) (v : Table → Visit w) (extra : Table → ℕ),
    (∀ t, extra t ≤ allowance) ∧
    ∀ t, p.perTable a u t ≤ R ^ ((v t).calls + extra t) * (afterOld u : ℝ)

omit [Nonempty Ω] in
theorem start_le {a : Answer} {w : Width} {u : ℚ} (hu : 0 ≤ u) (b : p.Start a w u) :
    p.cost u a ≤ (Sharp.charge w u : ℝ) := by
  obtain ⟨q,x,r,extra,s,hx,hr,he,hs,hc,h⟩ := b
  rw [cost,ex_prod]
  refine (ex_le_ex (fun t => h t)).trans ?_
  simpa only [Wire.Opening.statefulVisit,Wire.Opening.statefulFail] using
    Wire.Opening.statePrice w q x r hx hr extra he hs hc hu

omit [Nonempty Ω] in
theorem repeat_le {a : Answer} {u : ℚ} (hu : 0 ≤ afterOld u) (b : p.Repeat a u) :
    p.cost u a ≤ ((z 15 * reused u : ℚ) : ℝ) := by
  obtain ⟨w,v,extra,he,h⟩ := b
  rw [cost,ex_prod]
  refine ex_le_const fun t => (h t).trans ?_
  have g := mul_le_mul_of_nonneg_right (Sharp.repeat_le (v t) (he t)) (Rat.cast_nonneg.mpr hu)
  change _ ≤ ((z 15 * (zC 0 * afterOld u) : ℚ) : ℝ)
  rw [←mul_assoc,Rat.cast_mul,Rat.cast_mul]
  exact g

theorem assemble {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → p.Start a w (U (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → p.Repeat a (U (j+1))) :
    Sharp.Law p.frame j := by
  have hu : 0 ≤ U (j+1) := zero_le_one.trans (Sharp.bound.1 _ hj)
  have hr : 0 ≤ afterOld (U (j+1)) := (show ∀ i < 26, 0 ≤ afterOld (U (i+1)) by decide +kernel) j hj
  exact p.law hj len ⟨fun a w e => p.start_le hu (hf a w e),
    fun a e => p.repeat_le hr (ho a e)⟩

/-- Each plan supplies its own carry function, past failures, and
answer-dependent attempt. The two remaining cost hypotheses are local
to the post-owner continuations, including on failed attempts. -/
theorem moment (plans : ℕ → ℕ → H → Plan H (Table × Ω))
    (len : ∀ n j h, j < 26 → (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      (plans n j h).Start a w (U (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      (plans n j h).Repeat a (U (j+1)))
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (z 0 : ℝ)) :
    top * R * Retry.run (fun i j b => (plans i j b).frame) n 0 h < (2 : ℝ)^16 :=
  Sharp.moment (fun i j b => (plans i j b).frame)
    (fun i j b hj => (plans i j b).assemble hj (len i j b hj) (hf i j b hj) (ho i j b hj))
    n h ht htop

#print axioms assemble
#print axioms moment
end Plan
end
end Uniform2754.Calls.Digest
