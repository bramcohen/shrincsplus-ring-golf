import Uniform2754TransportWire
namespace Uniform2754.Menu.Transport
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- A selected entry at one degree in an examined prefix. -/
structure Mark where
  A : Type
  inst : DecidableEq A
  a : Site A Menu.Label
  d : ℕ
  hd : d ≤ 7
attribute [instance] Mark.inst

namespace Mark
variable (m : Mark)
def excluded := m.a.rivals m.d
def ok (x : Menu.Label) := Function.Injective (unary m.a m.d x)

theorem ok_iff (x : Menu.Label) : m.ok x ↔ x ∉ m.excluded := by
  constructor
  · intro inj he
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    obtain ⟨i,hi,e⟩ := mem_image.mp hm
    have ne : i ≠ m.a.selected := by intro h; subst i; exact hne e.symm
    have u : unary m.a m.d x ⟨i,hi⟩ = unary m.a m.d x ⟨m.a.selected,m.a.mem⟩ := by
      simp [unary,Site.rename,ne,e]
    exact ne (congrArg Subtype.val (inj u))
  · intro hx i j he
    exact Subtype.ext ((m.a.renamed m.hd hx i.property j.property).mp he)
end Mark

variable {D I S Ω : Type} [Fintype D] [DecidableEq D]

/-- All occurrences of a masked field use the same site, including losing pairs. -/
inductive Source (m : D → Mark) (I : Type) where
  | fixed (v : I → Menu.Label)
  | marked (j : D) (slot : I → ↥(m j).a.seen)

def value {m : D → Mark} (x : D → Menu.Label) : Source m I → I → Menu.Label
  | .fixed v => v
  | .marked j slot => fun i => unary (m j).a (m j).d (x j) (slot i)

structure Prefix (D I S : Type) where
  marks : D → Mark
  base : (D → Menu.Label) → Wire.Position → Fin 256 → Bool → Menu.Label
  fields : Field → Source marks I
  ctrl : Control (Read I) S
  start : S
  fuel : ℕ
  shows : Read I → Option Menu.Label ⊕ (Σ j, ↥(marks j).a.seen)
  accept : S × List (Read I) → Prop

namespace Prefix
variable (t : Prefix D I S)
def excluded (j : D) := (t.marks j).excluded
def keys (x : D → Menu.Label) := packet (t.base x) (fun f => value x (t.fields f))
def visible (x : D → Menu.Label) (r : Read I) : Option Menu.Label :=
  match t.shows r with
  | .inl v => v
  | .inr ⟨j,i⟩ => hide (t.marks j).a (t.marks j).d (x j) i.val

def trace (x : D → Menu.Label) := run t.ctrl (t.keys x) (t.visible x) t.fuel t.start []
def event (x : D → Menu.Label) := (∀ j, (t.marks j).ok (x j)) ∧ t.accept (t.trace x)

theorem clean (x : D → Menu.Label) :
    (∀ j, (t.marks j).ok (x j)) ↔ x ∈ box t.excluded := by
  simp [Mark.ok_iff,box,Fintype.mem_piFinset,allowed,excluded]

theorem identical {x y : D → Menu.Label} (hx : x ∈ box t.excluded)
    (hy : y ∈ box t.excluded) : t.trace x = t.trace y := by
  have hk : Same (t.keys x) (t.keys y) := by
    apply packet_same
    intro f
    cases t.fields f with
    | fixed v => exact fun _ _ => Iff.rfl
    | marked j slot =>
      intro i k
      exact unary_eq (t.marks j).a (t.marks j).hd
        (((t.marks j).ok_iff _).mp ((t.clean x).mpr hx j))
        (((t.marks j).ok_iff _).mp ((t.clean y).mpr hy j)) (slot i) (slot k)
  apply run_eq hk
  intro r
  unfold visible
  cases t.shows r with
  | inl => rfl
  | inr z => exact hidden _ _ _ _ _

theorem law [Fintype Ω] (family : Ω → Prefix D I S) (E : D → Finset Menu.Label)
    (fixed : ∀ w, (family w).excluded = E)
    (wt : Ω → ℚ) {x : D → Menu.Label} (hx : x ∈ box E)
    (hp : 0 < allObserved (fun z w => (family w).event (project z)) wt) :
    observed (fun z w => (family w).event (project z)) wt x /
      allObserved (fun z w => (family w).event (project z)) wt =
      ∏ j, mass (x j) / norm (E j) := by
  refine raw_invariant E (r:=fun y w => (family w).event y) (fun _ _ => Iff.rfl) ?_ ?_ wt hx hp
  · intro i u v hu hv _ w
    rw [←fixed w] at hu hv
    simp only [event,(family w).clean,hu,hv,(family w).identical hu hv]
  · intro z w event
    rw [←fixed w]
    exact ((family w).clean _).mp event.1

#print axioms law
#print axioms identical
end Prefix
end
end Uniform2754.Menu.Transport
