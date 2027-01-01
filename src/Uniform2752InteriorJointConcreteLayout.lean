import Uniform2752InteriorJointOrdinarySel
import Uniform2752InteriorJointFirstPayment
import Uniform2752InteriorJointOuterWindows
import Uniform2752InteriorBandFamily
import Uniform2752InteriorBandLateSel

/-! JointConcreteLayout2752 (InteriorJointFourClosure2752 §3.3). A concrete
site family for one outer fiber, as a `Sieve.Family` whose layout
(`Family.layout`) has the fields M5 (`middleSel`), the late and pre-first
windows (`late_sel`, `beforeSlot`) and M7 (`firstTriple`) name.

Sites are indexed by `Idx G`: one direct and one outer site per slot, one
marker site per slot and valid grid key (when its date is at most 45), one
first-root site per valid arc, fourteen arrival sites per date, and `G` guard
sites. The data of `Data` are fixed per fiber:
* `first`, `early`: the first slot (`first.val ≤ 27`);
* `guardPoint`: the point coordinate of each guard site;
* `B`, `poly`: the tariff constants and, per slot, the `(q, c)` of the slot's
  tariff polynomial (the `rate` fact of `middleSel` ties them to the inputs);
* `side`: the late forest side bit per slot;
* `firstFamily`, `firstCoeff`: the first-root marker products and their
  coefficients (triple branch: `classLists`; nontriple branch: M6);
* `dv`, `alpha`: the certified slot vectors and the donor scale.

Markers: none before the first slot; the first family at it; at early slots
`j < t ≤ 35` the grid family `family key (pool t) (polynomial B q c)`; at
late slots the late forest `forest (44 - t) (side t)` read through `mark t`.
Coefficients: the first coefficient at the first slot, the early coefficient
`earlyCoeff B q c (m.image key)` on early marker products, and one otherwise.
Donors: the certified vector over `alpha` on direct, outer and marker sites
at slots before 36 other than the first slot, and one otherwise. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Columns.Fanout RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Concrete

/-- The target of a path. -/
def target (w : Contacts.Path) : Target where
  pos := w.site
  dir := w.dir
  follows i := w.follows i

/-- Valid grid keys. -/
abbrev VKey := { p : Key // Later.Grid.valid p }

/-- Marker slots with a valid key whose date is at most 45. -/
abbrev MKey := { p : Slot × VKey // p.1.val + 2 + p.2.1.1.val ≤ 45 }

/-- Valid first-root arcs. -/
abbrev VArc := { a : Large.Arc // a.2.val ≤ 2^a.1.val }

/-- Site indices. -/
abbrev Idx (G : ℕ) := Slot ⊕ Slot ⊕ MKey ⊕ VArc ⊕ (Slot × Fin 14) ⊕ Fin G

structure Data (G : ℕ) where
  first : Slot
  early : first.val ≤ 27
  guardPoint : Fin G → ℕ
  B : Uniform2752InteriorBandTariff.Consts
  poly : Slot → ℕ × ℕ
  side : Slot → ℕ
  firstFamily : Finset (Finset VArc)
  firstCoeff : Finset VArc → ℚ
  firstCoeff0 : ∀ m, 0 ≤ firstCoeff m
  dv : Slot → List ℕ
  alpha : ℕ

namespace Data
variable {G : ℕ} (d : Data G)

def roleOf : Idx G → Role
  | .inl t => .direct t
  | .inr (.inl t) => .outer t
  | .inr (.inr (.inl p)) => .marker p.1.1 p.1.2.1.1
  | .inr (.inr (.inr (.inl a))) => .first d.first ⟨a.1.1.val, by omega⟩
  | .inr (.inr (.inr (.inr (.inl a)))) => .arrival a.1
  | .inr (.inr (.inr (.inr (.inr _)))) => .guard

def coordOf : Idx G → ℕ
  | .inr (.inr (.inl p)) => p.1.2.1.2.val
  | .inr (.inr (.inr (.inl a))) => a.1.2.val
  | .inr (.inr (.inr (.inr (.inr g)))) => d.guardPoint g
  | _ => 0

theorem limitOf (i : Idx G) : (d.roleOf i).date ≤ 45 := by
  rcases i with t | t | p | a | a | g
  · exact (show t.val ≤ 45 by omega)
  · exact (show t.val + 1 ≤ 45 by omega)
  · exact p.2
  · show d.first.val + 1 + a.1.1.val ≤ 45
    have := d.early
    omega
  · exact (show a.1.val ≤ 45 by omega)
  · exact (show 44 ≤ 45 by omega)

theorem validOf (i : Idx G) : Target.Valid d.first (d.roleOf i) (d.coordOf i) := by
  rcases i with t | t | p | a | a | g
  · trivial
  · trivial
  · exact p.1.2.2
  · exact ⟨rfl, a.2⟩
  · trivial
  · trivial

def request (i : Idx G) : Request d.first :=
  ⟨d.roleOf i, d.coordOf i, d.limitOf i, d.validOf i⟩

/-- The grid key of a site (marker sites only; `(0,0)` elsewhere). -/
def key : Idx G → Key
  | .inr (.inr (.inl p)) => p.1.2.1
  | _ => (0, 0)

/-- The marker sites of slot `t`. -/
def pool (t : Slot) : Finset (Idx G) :=
  univ.filter fun i => ∃ p : MKey, i = .inr (.inr (.inl p)) ∧ p.1.1 = t

/-- The first-root site of an arc. -/
def firstSite (a : VArc) : Idx G := .inr (.inr (.inr (.inl a)))

/-- The marker site at slot `t` of a late mark, when it is a valid key. -/
def mark (t : Slot) (a : EndTree.Mark) : Idx G :=
  if h : a.1 < 8 ∧ 0 ≤ a.2 ∧ a.2 ≤ 2^a.1 ∧ t.val + 2 + a.1 ≤ 45 then
    .inr (.inr (.inl ⟨(t, ⟨(⟨a.1, h.1⟩, ⟨a.2.toNat, by
      have := h.2.2.1
      have : (2:ℤ)^a.1 ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      omega⟩), by
      show a.2.toNat ≤ 2^a.1
      have := h.2.2.1
      have e : ((2^a.1 : ℕ) : ℤ) = 2^a.1 := by push_cast; rfl
      omega⟩), h.2.2.2⟩))
  else .inl t

def earlySlot (t : Slot) : Prop := d.first < t ∧ t.val ≤ 35

def markers (t : Slot) : Finset (Finset (Idx G)) :=
  if t = d.first then d.firstFamily.image (fun m => m.image firstSite)
  else if t < d.first then ∅
  else if t.val ≤ 35 then
    Later.family key (pool t) (Uniform2752InteriorBandTariff.polynomial d.B (d.poly t).1 (d.poly t).2)
  else (EndTree.forest (44 - t.val) (d.side t)).image (fun A => A.image (mark t))

def firstRead (m : Finset (Idx G)) : Finset VArc :=
  univ.filter fun a => firstSite a ∈ m

def coeff (t : Slot) (m : Finset (Idx G)) : ℚ :=
  if t = d.first then d.firstCoeff (firstRead m)
  else if m ∈ d.markers t ∧ d.earlySlot t then
    Reentry.InteriorFold.Joint.earlyCoeff d.B (d.poly t).1 (d.poly t).2 (m.image key)
  else 1

theorem coeff0 (t : Slot) (m : Finset (Idx G)) : 0 ≤ d.coeff t m := by
  unfold coeff
  split
  · exact d.firstCoeff0 _
  split
  · exact Reentry.InteriorFold.Joint.earlyCoeff_nonneg _ _ _ _
  · norm_num

def vec (t : Slot) (n : ℕ) : ℚ := ((d.dv t).getD n 0 : ℚ) / d.alpha

def donor : Idx G → ℚ
  | .inl t => if t ≠ d.first ∧ t.val ≤ 35 then d.vec t 0 else 1
  | .inr (.inl t) => if t ≠ d.first ∧ t.val ≤ 35 then d.vec t 1 else 1
  | .inr (.inr (.inl p)) =>
      if p.1.1 ≠ d.first ∧ p.1.1.val ≤ 35 then d.vec p.1.1 (2 + (Fanout.kind p.1.2.1).val)
      else 1
  | _ => 1

theorem donor0 (i : Idx G) : 0 ≤ d.donor i := by
  have v0 (t : Slot) (n : ℕ) : 0 ≤ d.vec t n := by unfold vec; positivity
  rcases i with t | t | p | a | a | g <;> simp only [donor] <;> (try split) <;> first | exact v0 _ _ | norm_num

/-- The concrete site family. -/
def family : Family (Idx G) where
  first := d.first
  early := d.early
  request := d.request
  markers := d.markers
  coeff := d.coeff
  donor := d.donor
  coeff0 := d.coeff0
  donor0 := d.donor0

/-! Layout facts named by `middleSel`, `late_sel`, `beforeSlot`, `firstTriple`. -/

variable (w : Target)

abbrev lay : Layout (Idx G) := (family d).layout w

theorem atSite_role (i : Idx G) : ((d.lay w).atSite i).role = d.roleOf i := rfl

theorem direct_unique (t : Slot) (x : Idx G) (h : ((d.lay w).atSite x).role = .direct t) :
    x = .inl t := by
  rw [atSite_role] at h
  rcases x with s | s | p | a | a | g <;> simp [roleOf] at h
  rw [h]

theorem outer_unique (t : Slot) (x : Idx G) (h : ((d.lay w).atSite x).role = .outer t) :
    x = .inr (.inl t) := by
  rw [atSite_role] at h
  rcases x with s | s | p | a | a | g <;> simp [roleOf] at h
  rw [h]

theorem direct_outer (t : Slot) : (.inl t : Idx G) ≠ .inr (.inl t) := Sum.inl_ne_inr

theorem direct_pool (t : Slot) : (.inl t : Idx G) ∉ pool t := by
  simp [pool]

theorem outer_pool (t : Slot) : (.inr (.inl t) : Idx G) ∉ pool t := by
  simp [pool]

theorem key_valid (t : Slot) : ∀ x ∈ pool (G := G) t, Later.Grid.valid (key x) := by
  intro x hx
  obtain ⟨p, rfl, _⟩ := (mem_filter.mp hx).2
  exact p.1.2.2

theorem key_inj (t : Slot) : Set.InjOn (key (G := G)) (↑(pool (G := G) t) : Set (Idx G)) := by
  intro x hx y hy e
  obtain ⟨p, rfl, hp⟩ := (mem_filter.mp hx).2
  obtain ⟨p', rfl, hp'⟩ := (mem_filter.mp hy).2
  have e' : p.1.2.1 = p'.1.2.1 := e
  have : p = p' := Subtype.ext (Prod.ext (hp.trans hp'.symm) (Subtype.ext e'))
  rw [this]

theorem markers_early {t : Slot} (e : d.earlySlot t) :
    (d.lay w).markers t = Later.family key (pool t)
      (Uniform2752InteriorBandTariff.polynomial d.B (d.poly t).1 (d.poly t).2) := by
  change d.markers t = _
  unfold markers
  rw [if_neg (ne_of_gt e.1), if_neg (not_lt.mpr e.1.le), if_pos e.2]

theorem coeff_early {t : Slot} (e : d.earlySlot t) :
    ∀ A ∈ (d.lay w).markers t, (d.lay w).coeff t A =
      Reentry.InteriorFold.Joint.earlyCoeff d.B (d.poly t).1 (d.poly t).2 (A.image key) := by
  intro A hA
  change d.coeff t A = _
  unfold coeff
  rw [if_neg (ne_of_gt e.1), if_pos ⟨hA, e⟩]

theorem markers_before {t : Slot} (pre : t < d.first) : (d.lay w).markers t = ∅ := by
  change d.markers t = _
  unfold markers
  rw [if_neg (ne_of_lt pre), if_pos pre]

theorem markers_late {t : Slot} (post : d.first < t) (late : 36 ≤ t.val) :
    (d.lay w).markers t = (EndTree.forest (44 - t.val) (d.side t)).image (fun A => A.image (mark (G := G) t)) := by
  change d.markers t = _
  unfold markers
  rw [if_neg (ne_of_gt post), if_neg (not_lt.mpr post.le), if_neg (by omega)]

theorem coeff_late {t : Slot} (post : d.first < t) (late : 36 ≤ t.val) :
    ∀ A ∈ (d.lay w).markers t, (d.lay w).coeff t A = 1 := by
  intro A _
  change d.coeff t A = _
  unfold coeff
  rw [if_neg (ne_of_gt post), if_neg (fun h => by have := h.2.2; omega)]

theorem coeff_single {t : Slot} (ne : t ≠ d.first) {x : Idx G} (hx : {x} ∉ (d.lay w).markers t) :
    (d.lay w).coeff t {x} = 1 := by
  change d.coeff t {x} = _
  unfold coeff
  rw [if_neg ne, if_neg (fun h => hx h.1)]

theorem first_markers : (d.lay w).markers (d.lay w).first = d.firstFamily.image (fun m => m.image (firstSite (G := G))) := by
  change d.markers d.first = _
  unfold markers
  rw [if_pos rfl]

theorem donor_late_direct {t : Slot} (late : 36 ≤ t.val) : (d.lay w).donor (.inl t) = 1 := by
  change d.donor (.inl t) = 1
  simp only [donor]
  rw [if_neg (fun h => by have := h.2; omega)]

theorem donor_late_outer {t : Slot} (late : 36 ≤ t.val) : (d.lay w).donor (.inr (.inl t)) = 1 := by
  change d.donor (.inr (.inl t)) = 1
  simp only [donor]
  rw [if_neg (fun h => by have := h.2; omega)]

theorem donor_late_pool {t : Slot} (late : 36 ≤ t.val) : ∀ x ∈ pool t, (d.lay w).donor x = 1 := by
  intro x hx
  obtain ⟨p, rfl, hp⟩ := (mem_filter.mp hx).2
  show d.donor (.inr (.inr (.inl p))) = 1
  simp only [donor]
  rw [if_neg (fun h => by rw [hp] at h; have := h.2; omega)]

theorem donor_direct {t : Slot} (ne : t ≠ d.first) (le : t.val ≤ 35) :
    (d.lay w).donor (.inl t) = d.vec t 0 := by
  change d.donor (.inl t) = _
  simp only [donor]
  rw [if_pos ⟨ne, le⟩]

theorem donor_outer {t : Slot} (ne : t ≠ d.first) (le : t.val ≤ 35) :
    (d.lay w).donor (.inr (.inl t)) = d.vec t 1 := by
  change d.donor (.inr (.inl t)) = _
  simp only [donor]
  rw [if_pos ⟨ne, le⟩]

theorem donor_pool {t : Slot} (ne : t ≠ d.first) (le : t.val ≤ 35) :
    ∀ x ∈ pool t, (d.lay w).donor x = d.vec t (2 + (Fanout.kind (key x)).val) := by
  intro x hx
  obtain ⟨p, rfl, hp⟩ := (mem_filter.mp hx).2
  show d.donor (.inr (.inr (.inl p))) = _
  simp only [donor]
  rw [if_pos ⟨hp ▸ ne, hp ▸ le⟩]
  rw [hp]
  rfl

#print axioms Data.family
#print axioms Data.direct_unique
#print axioms Data.key_inj
#print axioms Data.markers_early
#print axioms Data.coeff_early
#print axioms Data.coeff_late
#print axioms Data.donor_pool
end Data
end Concrete
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
