import Uniform2752RetainedPathBill
import Uniform2752RetainedCover

/-! RetainedContact2752 §§7–9. Start with the original ticket pairs.
Split once by supported branch, then by timeline and initial owner set.
Use the same layers for the two exit thresholds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Sheet (k : Fin 3) (q e j : ℕ) (b : Bool) where
  p : Data q
  [fs : Fintype p.Shift]
  I : Type
  [fi : Fintype I]
  t : I → p.Timeline
  valid : ∀ i, p.admissible k e (t i)
  u : ∀ i, Data.Positions p k j b (t i)
  localChange : ∀ i, p.IsLocal k j (t i)
  prices : ∀ i c z, 0 ≤ p.entry k j (t i) c z
  S : Type
  A : Type
  [states : Fintype S]
  [labels : Fintype A]
  ts : List (Paths.Step S A)
  v : PairVec S
  w : PairVec S
  hv : 0 ≤ v
  hw : 0 ≤ w
  route : I ↪ Paths.Full ts
  peak : ∀ i, Paths.selected ts (route i)
  start : ∀ i, (q.choose (p.incoming (t i)) : ℚ) * p.factor k (t i) 0 ≤ v.1 (route i).1
  normal : ∀ i, v.1 (route i).1 * p.initial.normal ≤ v.2 (route i).1
  check : ∀ i, Data.Tracks w (p.entry k j (t i) .normal) (p.update k j (t i))
    (p.guard (t i) (u i).h (u i).count) univ ts (route i).1 (route i).2

attribute [instance] Sheet.fs Sheet.fi Sheet.states Sheet.labels

variable {k : Fin 3} {q e j : ℕ} {b : Bool}

namespace Sheet
variable (s : Sheet k q e j b)

def total (outer : Bool) := Paths.total outer s.v s.w s.ts

theorem compare (hj : j < 36) (cap : s.p.physicalCap k e j b) :
    ∑ i, (s.u i).value ≤ s.total true - s.total false :=
  Data.contraction hj cap s.t s.valid s.u s.v s.w s.hv s.hw s.ts s.route s.peak
    (fun i => (s.u i).path_price (s.localChange i) (s.prices i) s.v s.w s.hv s.ts
      (s.route i) (s.start i) (s.normal i) (s.check i))

structure Cover (E : Draw q → Prop) where
  time : Draw q → s.I
  owners : Draw q → Finset (Fin q)
  size : ∀ x, E x → (owners x).card = s.p.incoming (s.t (time x))
  fiber : ∀ i S, S ∈ powersetCard (s.p.incoming (s.t i)) univ →
    ∑ x ∈ (univ.filter E).filter (fun x => time x = i) with owners x = S,
      unit x E ≤ (s.u i).x S

theorem Cover.bound {E : Draw q → Prop} (a : s.Cover E) :
    prob q (fun u r => E (u,r)) ≤ ∑ i, (s.u i).value := by
  have cut : (∑ x ∈ univ.filter E, unit x E) = ∑ x, unit x E := by
    refine sum_subset (filter_subset _ _) fun x hx h => ?_
    have bad : ¬ E x := fun he => h (mem_filter.mpr ⟨hx,he⟩)
    simp [unit,Contacts.Masks.ind,bad]
  rw [average E,← cut]
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (a.time x))]
  refine sum_le_sum fun i _ => ?_
  have map : ∀ x ∈ (univ.filter E).filter (fun x => a.time x = i),
      a.owners x ∈ powersetCard (s.p.incoming (s.t i)) univ := by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    rw [← e]
    exact mem_powersetCard.mpr ⟨subset_univ _,a.size x (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to map]
  exact sum_le_sum (a.fiber i)

end Sheet
/-- A single branch uses one step list and one pair of endpoint tests.
The two directed evaluations are compared separately. -/
structure Checked (k : Fin 3) (q e j : ℕ) (b : Bool) (E : Draw q → Prop) (cap : ℚ) where
  sheet : Sheet k q e j b
  cover : sheet.Cover E
  physical : sheet.p.physicalCap k e j b
  upper : ℚ
  lower : ℚ
  up : sheet.total true ≤ upper
  down : lower ≤ sheet.total false
  numeric : upper - lower ≤ cap

theorem Checked.bound {E : Draw q → Prop} {cap : ℚ}
    (h : Checked k q e j b E cap) (hj : j < 36) :
    prob q (fun a r => E (a,r)) ≤ cap :=
  (Sheet.Cover.bound _ h.cover).trans ((h.sheet.compare hj h.physical).trans
    ((bracket_cap h.up h.down).trans h.numeric))

structure Dates (k : Fin 3) (q : ℕ) (J : Finset ℕ) where
  supported : ℕ → Bool → Prop
  tag : ℕ → ℕ → Draw q → Bool
  cap : ℕ → ℕ → Bool → ℚ
  valid : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J, ∀ x,
    occurred k q e j x → supported j (tag e j x)
  paid : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J, ∀ b, supported j b →
    Checked k q e j b (fun x => occurred k q e j x ∧ tag e j x = b) (cap e j b)

namespace Dates
variable {J : Finset ℕ} (d : Dates k q J)

def price (e : ℕ) :=
  W k q * ∑ j ∈ J, ∑ b : Bool, if d.supported j b then d.cap e j b else 0

theorem endpoint (hj : ∀ j ∈ J, j < 36)
    (e : ℕ) (he : e ∈ endpoints false (extra k q)) :
    peakCost k q J e ≤ d.price e := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j h => ?_) (W_nonneg k q)
  refine (split_flag (occurred k q e j) (d.tag e j) (d.supported j) (d.valid e he j h)).le.trans ?_
  refine sum_le_sum fun b _ => ?_
  by_cases ok : d.supported j b
  · rw [if_pos ok,if_pos ok]
    exact (d.paid e he j h b ok).bound (hj j h)
  · rw [if_neg ok,if_neg ok]

def quote (hj : ∀ j ∈ J, j < 36)
    {s t lo l r : ℚ}
    (old : ¬ (k = 1 ∧ q = 29) → newPrice d.price k q s ≤ t)
    (change : k = 1 ∧ q = 29 → ∃ x, common d.price k q s + x ≤ t ∧
      lo ≤ x ∧ d.price 4 ≤ l ∧ d.price 5 ≤ r) :
    Quote k q J s t lo l r :=
  ⟨d.price,d.endpoint hj,old,change⟩

end Dates

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
