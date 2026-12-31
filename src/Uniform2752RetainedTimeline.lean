import Uniform2752RetainedTicket

/-! RetainedContact2752 §§1–3,7. Fix the plan, tariff, cyclic book
and coverage data. The physical input below has the binders of
FirstCover.Tariff.covers_histories from the heavy-retained branch,
Uniform2752LargeFirstShiftCost.lean. A direction change acts separately
in each block before the history sum is factored. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset FirstCover Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

structure Data (q : ℕ) where
  Timeline : Type
  Shift : Type
  Route : Type
  routes : Finset Route
  triple : Route → Bool
  nearTag : Route → ℕ
  limit : ∀ x ∈ routes, nearTag x ≤ 6
  initial : Front
  admissible : Fin 3 → ℕ → Timeline → Prop
  incoming : Timeline → ℕ
  terminalRate : Timeline → ℕ
  routeAt : Fin 3 → ℕ → Timeline → Finset (Fin q) →
    ∀ {n : ℕ}, (Fin n → Shift) → Route → Ticket → ℚ
  Sample : Fin 3 → Timeline → Change → Fin 11 → Type
  [finite : ∀ k t c z, Fintype (Sample k t c z)]
  blockCost : ∀ k, ℕ → ∀ t, (Fin 11 → Bits) → ∀ c z, Sample k t c z → ℚ
  orientation : ∀ k j t d d' c z, ∃ f : Sample k t c z ≃ Sample k t c z,
    ∀ x, blockCost k j t d c z x = blockCost k j t d' c z (f x)

attribute [instance] Data.finite

namespace Data
variable {q : ℕ} (p : Data q)

def dirs (w : Path) (z : Fin 11) (i : Fin 4) := w.dir (Front.slot z i)

abbrev History (k : Fin 3) (t : p.Timeline) (c : Change) :=
  ∀ z, p.Sample k t c z

def factor (k : Fin 3) (t : p.Timeline) (n : ℕ) :=
  ((p.terminalRate t : ℚ)/2048)^n *
    (((Event.width k - 1)^(q-p.incoming t) : ℕ) : ℚ) / ((Event.width k^q : ℕ) : ℚ)

def shiftCost (k : Fin 3) (j : ℕ) (t : p.Timeline) (n : ℕ)
    (w : Path) (c : Change) (x : p.History k t c) :=
  (∏ z, p.blockCost k j t (dirs w) c z (x z)) * p.factor k t n

def price (k : Fin 3) (j : ℕ) (t : p.Timeline) (n : ℕ) (c : Change) :=
  (∏ z, ∑ x, p.blockCost k j t (fun _ _ => false) c z x) * p.factor k t n

theorem sum_price (k : Fin 3) (j : ℕ) (t : p.Timeline) (n : ℕ) (w : Path) (c : Change) :
    (∑ x, p.shiftCost k j t n w c x) = p.price k j t n c := by
  unfold shiftCost price
  rw [← sum_mul,← Fintype.prod_sum (p.blockCost k j t (dirs w) c)]
  refine congrArg (· * p.factor k t n) (prod_congr rfl fun z _ => ?_)
  obtain ⟨f,h⟩ := p.orientation k j t (dirs w) (fun _ _ => false) c z
  exact Fintype.sum_equiv f _ _ h

def physicalCap (k : Fin 3) (e j : ℕ) (b : Bool) : Prop :=
  ∀ t, p.admissible k e t → ∀ S : Finset (Fin q), S.card = p.incoming t →
    ∀ n : Fin 5, ∀ δ : Fin n.val → p.Shift,
      let D := p.routes.filter fun xs => p.triple xs = b
      let F := p.routeAt k j t S δ
      let bill := fun (r : Ticket) (c : Change) => ∑ x, p.shiftCost k j t n.val (Event.path k r) c x
      Physical.physicalCap D p.nearTag F p.initial bill (exitChange k j)

theorem grouped {k : Fin 3} {e j : ℕ} {b : Bool} (hj : j < 36)
    (cap : p.physicalCap k e j b) (t : p.Timeline) (ht : p.admissible k e t)
    (S : Finset (Fin q)) (hs : S.card = p.incoming t)
    (n : Fin 5) (δ : Fin n.val → p.Shift) :
    (∑ xs ∈ p.routes with p.triple xs = b, avg (p.routeAt k j t S δ xs)) ≤
      mixture p.initial j (p.price k j t n.val) :=
  age_sum _ p.nearTag _ p.initial k (by omega)
    (fun r c => ∑ x, p.shiftCost k j t n.val (Event.path k r) c x) _
    (fun x hx => p.limit x (mem_filter.mp hx).1)
    (fun r c => p.sum_price k j t n.val (Event.path k r) c) (cap t ht S hs n δ)

end Data
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
