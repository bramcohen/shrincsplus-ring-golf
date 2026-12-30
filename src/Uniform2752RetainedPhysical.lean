import Uniform2752RetainedContact

/-! RetainedContact2752 §§1–3. Obtain the age-bill cap of
Uniform2752LargeFirstShiftCost.lean on the heavy-retained branch
with its timeline, owner set and ordered shifts fixed. The mask is
the whole evaluated sequence. Count one order for each naming of
arrivals, including ties. Keep the price on its exact mask fiber. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset FirstCover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

structure Record (β H : ℚ) where
  X : Type
  M : Type
  [fx : Fintype X]
  [fm : Fintype M]
  out : X → M
  contribution : M → ℚ
  tape : X → ℚ
  cost : X → HistoryCost
  schedule : ∀ x, Schedule (cost x) β H
  chronological : ∀ x, tape x ≤ (schedule x).bill

attribute [instance] Record.fx Record.fm

variable {β H : ℚ}

def transport (r : Record β H) : Prop :=
  ∀ m, r.contribution m ≤ ∑ x with r.out x = m, (r.cost x).projected * r.tape x

theorem grouped (r : Record β H) (h : transport r) :
    ∑ m, r.contribution m ≤ β * H * ∑ x, (r.cost x).quote := by
  refine (sum_le_sum fun m _ => h m).trans ?_
  rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (r.out x)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← HistoryCost.cancel]
  exact mul_le_mul_of_nonneg_left ((r.chronological x).trans (r.schedule x).fixed)
    (mul_nonneg (r.cost x).rank_nn (r.cost x).bits_pos.le)

structure Slice (β H value price : ℚ) where
  records : Record β H
  exactValue : value = ∑ m, records.contribution m
  exactPrice : ∑ x, (records.cost x).quote = price
  physical : transport records

theorem Slice.bound {value price : ℚ} (a : Slice β H value price) :
    value ≤ β * H * price := by
  rw [a.exactValue]
  exact (grouped _ a.physical).trans_eq (congrArg (β * H * ·) a.exactPrice)

inductive Exits (H value : ℚ) (price : Bool → ℚ) : Type 1
  | common (eq : price false = price true) (s : Slice 1 H value (price false))
  | separate (l r : ℚ) (split : value = l+r)
      (first : Slice (1/2) H l (price false)) (second : Slice (1/2) H r (price true))

theorem Exits.bound {value : ℚ} {price : Bool → ℚ} (a : Exits H value price) :
    value ≤ H * avg price := by
  have eq : avg price = (price false + price true)/2 := by
    simp [avg,add_comm]
  rw [eq]
  cases a with
  | common same s => linarith [s.bound,congrArg (fun x => H*x) same]
  | separate l r split first second =>
    rw [split]
    exact two_exits first.bound second.bound

variable {X : Type}

/-- Specialize D to routes of the chosen triple status, F to routeAt,
change to the scan with the indicated exit and price to the history sum.
No independence of price from the target ticket is needed. -/
def physicalCap (D : Finset X) (nearTag : X → ℕ) (F : X → Ticket → ℚ)
    (initial : Front) (price : Ticket → Change → ℚ)
    (change : Ticket → Fin 6 → Bool → Change) : Prop :=
    (∀ r, ∑ x ∈ D with nearTag x = 0, F x r ≤ initial.zero * price r .normal) ∧
    ∀ a : Fin 6, ∀ r, ∑ x ∈ D with nearTag x = a.val+1, F x r ≤
      initial.mass a * avg (fun exit => price r (change r a exit))

theorem physicalCap_of_transport (D : Finset X) (nearTag : X → ℕ) (F : X → Ticket → ℚ)
    (initial : Front) (price : Ticket → Change → ℚ)
    (change : Ticket → Fin 6 → Bool → Change)
    (start : ∀ r, Slice 1 initial.zero (∑ x ∈ D with nearTag x = 0, F x r) (price r .normal))
    (age : ∀ a : Fin 6, ∀ r, Exits (initial.mass a)
      (∑ x ∈ D with nearTag x = a.val+1, F x r) (fun e => price r (change r a e))) :
    physicalCap D nearTag F initial price change := by
  refine ⟨fun r => ?_, fun a r => (age a r).bound⟩
  simpa only [one_mul] using (start r).bound

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
