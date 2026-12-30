import Uniform2752InteriorJointProduct
import Uniform2752InteriorBandPartition
import Alias29Batch

/-! The path family of the interior joint closure (InteriorJointClosure2752
section 2.2) from the data of each draw: the draw-determined fields `base`,
the site witnesses `wit`, and the four factor masses. A description has mass
only if it fills `base` with some choice, and then the product of the factor
masses of that choice. `pos` and `valid` hold for any such data whose base keys
are valid. The cover follows from the four factor bounds by injection. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Joint

variable {k : Fin 3} {q : ℕ}

/-- The data a draw determines. -/
structure DrawData (k : Fin 3) (q : ℕ) where
  base : Desc k q
  wit : Choice q → ReqSite → Option (Fin q)
  g1 : InjTuple 28 Sieve.Small.Marker → ℚ
  g2 : Fin 44 → OrdTerm → ℚ
  g3 : Fin 44 → InjTuple 14 (Fin q) → ℚ
  g4 : InjTuple 4 (Fin q) → ℚ

/-- The product of the factor masses of a choice. -/
def DrawData.weight (D : DrawData k q) (c : Choice q) : ℚ :=
  D.g1 c.1 * (∏ t, D.g2 t (c.2.1 t)) * (∏ s, D.g3 s (c.2.2.1 s)) * D.g4 c.2.2.2

/-- The mass of a description: the weight of the choice it fills, if any. -/
def DrawData.mass (D : DrawData k q) (x : Desc k q) : ℚ :=
  ∑ c, if fill D.base D.wit c = x then D.weight c else 0

structure DrawData.Pos (D : DrawData k q) : Prop where
  p1 : ∀ x, 0 ≤ D.g1 x
  p2 : ∀ t x, 0 ≤ D.g2 t x
  p3 : ∀ s x, 0 ≤ D.g3 s x
  p4 : ∀ x, 0 ≤ D.g4 x

theorem DrawData.weight_nonneg {D : DrawData k q} (h : D.Pos) (c : Choice q) :
    0 ≤ D.weight c :=
  mul_nonneg (mul_nonneg (mul_nonneg (h.p1 _) (prod_nonneg fun t _ => h.p2 t _))
    (prod_nonneg fun s _ => h.p3 s _)) (h.p4 _)

theorem DrawData.mass_nonneg {D : DrawData k q} (h : D.Pos) (x : Desc k q) : 0 ≤ D.mass x :=
  sum_nonneg fun c _ => by split <;> first | exact D.weight_nonneg h c | exact le_rfl

theorem DrawData.mass_fill (D : DrawData k q) (c : Choice q) :
    D.mass (fill D.base D.wit c) = D.weight c := by
  unfold DrawData.mass
  rw [sum_eq_single c]
  · rw [if_pos rfl]
  · intro c' _ ne
    rw [if_neg fun h => ne (fill_injective D.base D.wit h)]
  · intro h; exact absurd (mem_univ c) h

/-- A description with mass fills the base, so it has the base's key. -/
theorem DrawData.key_of_mass (D : DrawData k q) {x : Desc k q} (h : D.mass x ≠ 0) :
    descKey x = descKey D.base := by
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero h
  have e : fill D.base D.wit c = x := by
    by_contra ne
    exact hc (if_neg ne)
  rw [← e]
  rfl

/-- The cover of one draw from the four factor bounds. -/
theorem DrawData.cover (D : DrawData k q) (h : D.Pos)
    (o1 : 1 ≤ ∑ x, D.g1 x) (o2 : ∀ t, 1 ≤ ∑ x, D.g2 t x) (o3 : ∀ s, 1 ≤ ∑ x, D.g3 s x)
    (o4 : 1 ≤ ∑ x, D.g4 x) : 1 ≤ ∑ x, D.mass x :=
  cover_of_fill D.mass (D.mass_nonneg h) D.base D.wit D.g1 D.g2 D.g3 D.g4 h.p1 h.p2 h.p3 h.p4
    o1 o2 o3 o4 fun c => (D.mass_fill c).ge

/-- The data on the event `E`, off it no mass. -/
structure Family (k : Fin 3) (q : ℕ) where
  E : Bucket q → Ticket → Prop
  data : Bucket q → Ticket → DrawData k q
  pos : ∀ a r, E a r → (data a r).Pos
  valid : ∀ a r, E a r → (descKey (data a r).base).Valid k q

def Family.mass (F : Family k q) (x : Desc k q) (a : Bucket q) (r : Ticket) : ℚ :=
  if F.E a r then (F.data a r).mass x else 0

theorem Family.mass_nonneg (F : Family k q) (x : Desc k q) (a : Bucket q) (r : Ticket) :
    0 ≤ F.mass x a r := by
  unfold Family.mass
  split
  · exact (F.data a r).mass_nonneg (F.pos a r ‹_›) x
  · exact le_rfl

theorem Family.valid' (F : Family k q) (x : Desc k q) (a : Bucket q) (r : Ticket)
    (h : F.mass x a r ≠ 0) : (descKey x).Valid k q := by
  unfold Family.mass at h
  split at h
  · rw [(F.data a r).key_of_mass h]
    exact F.valid a r ‹_›
  · exact absurd rfl h

theorem Family.cover (F : Family k q) {a : Bucket q} {r : Ticket} (e : F.E a r)
    (o1 : 1 ≤ ∑ x, (F.data a r).g1 x) (o2 : ∀ t, 1 ≤ ∑ x, (F.data a r).g2 t x)
    (o3 : ∀ s, 1 ≤ ∑ x, (F.data a r).g3 s x) (o4 : 1 ≤ ∑ x, (F.data a r).g4 x) :
    1 ≤ ∑ x, F.mass x a r := by
  simp only [Family.mass, if_pos e]
  exact (F.data a r).cover (F.pos a r e) o1 o2 o3 o4

#print axioms Family.valid'
#print axioms Family.cover
end InteriorFold.Joint
end
end Short2755.Primary.RootGame.Alias29.Reentry
