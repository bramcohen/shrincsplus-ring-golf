import Uniform2752InteriorBandTargetSite
import Uniform2752InteriorBandBudget

/-! The ordinary marker fanout at one lag. A reachable physical
donor contributes to the interval of its own age and position,
relative to the root's outer subtree. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Fanout
abbrev Key := Fin 8 × Fin 129

def origin (w : Target) (t : Slot) : ℤ :=
  4 * (w.pos t.val).val + 3 * (!(w.dir t.val)).toNat

def column (w : Target) (t : Slot) (b : Site) :=
  (b.point.val - size (b.role.date-t.val-2) * origin w t) % 2049

def hit (d : ℕ) (x z : ℤ) := (z - size d * (1024+x)) % 2049 < size d

instance (d : ℕ) (x z : ℤ) : Decidable (hit d x z) := by unfold hit; infer_instance

theorem reachable {y r x z : ℤ} {d i : ℕ}
    (contact : reaches r d y)
    (src : same r (size i * z + 1024 + x)) :
    hit d x ((y-size (i+d)*z) % 2049) := by
  obtain ⟨u,lo,hi,e⟩ := contact
  have mul : same (size d * r) (size d * (size i * z + 1024 + x)) := by
    unfold same at src ⊢
    rw [Int.mul_emod,src,← Int.mul_emod]
  have eq : size d * (size i * z + 1024 + x) =
      size (i+d)*z + size d*(1024+x) := by rw [size_add]; ring
  rw [eq] at mul
  unfold hit
  unfold same at e mul
  omega

def entry (n : ℕ) (z : ℤ) (p : Key) : ℚ :=
  let d := n - (p.1.val+2)
  if p.2.val ≤ 2^p.1.val ∧ 1 ≤ d ∧ d ≤ 10 ∧ hit d p.2.val z then
    2^(11-d)-1 else 0

theorem entry_nonneg (n : ℕ) (z : ℤ) (p : Key) : 0 ≤ entry n z p := by
  unfold entry
  dsimp only
  split
  · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact le_rfl

def Shows (w : Target) (t : Slot) (a : Site) (p : Key) :=
  a.role = .marker t p.1 ∧ p.2.val ≤ 2^p.1.val ∧
  same a.point.val (size p.1.val * origin w t + 1024 + p.2.val)

theorem bound {w : Target} {t : Slot} {a : Site} {p : Key} (s : Shows w t a p)
    (b : Site) : rate a b ≤ entry (b.role.date-t.val) (column w t b) p := by
  have er : rate a b = excess a b := by simp [rate,s.1]
  rw [er]
  by_cases h : Eligible a b
  · obtain ⟨lo,hi,_,r⟩ := h
    have date : a.role.date = t.val + 2 + p.1.val := by rw [s.1,Role.date]
    let d := b.role.date - a.role.date
    have eq : b.role.date-t.val-(p.1.val+2) = d := by unfold d; omega
    have reach : hit d p.2.val (column w t b) := by
      unfold column
      rw [show b.role.date-t.val-2 = p.1.val + d by unfold d; omega]
      exact reachable r s.2.2
    unfold entry
    dsimp only
    rw [eq,if_pos ⟨s.2.1,by unfold d; omega,by unfold d; omega,reach⟩]
    unfold excess
    split
    · exact le_rfl
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [excess,if_neg h]
  exact entry_nonneg _ _ _

#print axioms bound
end Fanout
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
