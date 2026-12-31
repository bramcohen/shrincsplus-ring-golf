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

/-! RetainedContact2752 §2. Work with pairs of a named order and a
completion. Project this finite sum to the output history. The
weight identity applies even when two draws carry the same word. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Layout where
  n : Fin 11 → ℕ
  runs : ℕ
  read : Fin runs → Finset (Fin 4)
  bits : Fin runs → Bits

namespace Layout
variable (l : Layout)

abbrev Order := ∀ z, Equiv.Perm (Fin (l.n z))
abbrev Pad := ∀ i, {u : Bits // ∀ j ∈ l.read i, u j = l.bits i j}
abbrev Choices := l.Order × l.Pad

def share := (∏ z, (1:ℚ) / (l.n z).factorial) * (reads l.read / 16^l.runs)

theorem normalized : ∑ _ : l.Choices, l.share = 1 := by
  have o : (∑ _ : l.Order, ∏ z, (1:ℚ) / (l.n z).factorial) = 1 := by
    let f := fun z (_ : Equiv.Perm (Fin (l.n z))) => (1:ℚ) / (l.n z).factorial
    change (∑ p : l.Order, ∏ z, f z (p z)) = 1
    rw [← Fintype.prod_sum f]
    exact prod_eq_one fun z _ => orders_weight _
  have c := complete_weight l.read l.bits
  rw [Fintype.card_fin] at c
  rw [Fintype.sum_prod_type]
  unfold share
  rw [sum_comm]
  simp only [← sum_mul,o,one_mul]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact c

end Layout

variable {β H : ℚ} {r : Record β H}

structure Encoding (r : Record β H) where
  T : Type
  [ft : Fintype T]
  weight : T → ℚ
  data : T → Layout
  mask : T → r.M
  history : ∀ t, (data t).Choices → r.X
  preserve : ∀ t u, r.out (history t u) = mask t
  physical : ∀ m, r.contribution m = ∑ t with mask t = m, weight t

attribute [instance] Encoding.ft

namespace Encoding
variable (e : Encoding r)

abbrev Named := Σ t, (e.data t).Choices

def targets (u : e.Named) := e.history u.1 u.2

def mass (u : e.Named) := e.weight u.1 * (e.data u.1).share

theorem partition (m : r.M) :
    r.contribution m = ∑ u : e.Named with r.out (e.targets u) = m, e.mass u := by
  rw [e.physical,sum_filter,sum_filter,Fintype.sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  simp only [targets,mass,e.preserve]
  by_cases h : e.mask t = m
  · simp only [h,if_true,← mul_sum,Layout.normalized,mul_one]
  · simp [h]

theorem transport_of_fibers
    (compatible : ∀ x, ∑ u : e.Named with e.targets u = x, e.mass u ≤
      (r.cost x).projected * r.tape x) : transport r := by
  intro m
  rw [e.partition]
  refine le_trans ?_ (sum_le_sum fun x _ => compatible x)
  have map : ∀ u ∈ univ.filter (fun u : e.Named => r.out (e.targets u) = m),
      e.targets u ∈ univ.filter (fun x => r.out x = m) :=
    fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  have eq := sum_fiberwise_of_maps_to map e.mass
  rw [← eq]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun h => h.symm ▸ (mem_filter.mp hx).2


/-- At one output history, recovering the rank assignment and the
ordered list of labels is sufficient. The target sum may include
additional compatible injections. -/
theorem aligned {Y : r.X → Type}
    (terms : ∀ x, Finset (Y x)) (pay : ∀ x, Y x → ℚ)
    (sumT : ∀ x, r.tape x = ∑ y ∈ terms x, pay x y)
    (nn : ∀ x, ∀ y ∈ terms x, 0 ≤ pay x y)
    (code : ∀ x, e.Named → Y x)
    (into : ∀ x u, e.targets u = x → code x u ∈ terms x)
    (recover : ∀ x u v, e.targets u = x → e.targets v = x → code x u = code x v → u = v)
    (weight : ∀ x u, e.targets u = x →
      e.mass u ≤ (r.cost x).projected * pay x (code x u)) : transport r := by
  apply e.transport_of_fibers
  intro x
  let s := univ.filter fun u => e.targets u = x
  have sub : s.image (code x) ⊆ terms x := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact into x u (mem_filter.mp hu).2
  have inj : Set.InjOn (code x) ↑s :=
    fun u hu v hv => recover x u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have pos : 0 ≤ (r.cost x).projected :=
    mul_nonneg (r.cost x).rank_nn (r.cost x).bits_pos.le
  rw [sumT,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun y hy _ => mul_nonneg pos (nn x y hy)))
  rw [sum_image inj]
  exact sum_le_sum fun u hu => weight x u (mem_filter.mp hu).2

end Encoding
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical
