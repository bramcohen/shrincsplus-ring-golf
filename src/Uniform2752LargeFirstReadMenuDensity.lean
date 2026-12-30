import Uniform2752LargeFirstReadPhysicalPort
import Uniform2752LargeFirstReadPickOrigin

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

def menuDomain (w : Path) (j : ℕ) (T : ℕ → Terms) (s : ℕ) :=
  if s < 36 then portSet w s else
    (Refresh.menu w j s (T s)).biUnion (pickSites w s)

def density (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices) (s : ℕ) (y : ℕ × ℕ) : ℚ :=
  if s < 36 then portPrice w s (A s) y else
    if y ∈ menuDomain w j T s then 1 else 0

theorem density_nn (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (ha : ∀ s i, 0 ≤ A s i) (s : ℕ) (y : ℕ × ℕ) : 0 ≤ density w j T A s y := by
  unfold density portPrice
  split_ifs <;> first | exact ha _ _ | exact zero_le_one | exact le_rfl

theorem density_support (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (s : ℕ) (y : ℕ × ℕ) (nz : density w j T A s y ≠ 0) : y ∈ menuDomain w j T s := by
  by_contra h
  by_cases early : s < 36
  · rw [menuDomain,if_pos early] at h
    exact nz (by simp [density,early,portPrice,h])
  exact nz (by simp [density,early,h])

theorem density_late (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (s : ℕ) (late : 36 ≤ s) (m : Pick) (hm : m ∈ Refresh.menu w j s (T s))
    (y : ℕ × ℕ) (hy : y ∈ pickSites w s m) : density w j T A s y = 1 := by
  have mem : y ∈ menuDomain w j T s := by
    rw [menuDomain,if_neg (not_lt.mpr late)]
    exact mem_biUnion.mpr ⟨m,hm,hy⟩
  rw [density,if_neg (not_lt.mpr late),if_pos mem]

theorem density_rooted (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (s : ℕ) (y : ℕ × ℕ) (nz : density w j T A s y ≠ 0) : rooted w s y := by
  have h := density_support w j T A s y nz
  rw [menuDomain] at h
  split at h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rcases p with (_|_)|k
    · exact pick_rooted (j := j) (T := T s) (m := .inl false)
        (by simp [Refresh.menu]) (by simp [portPoint,pickSites])
    · exact pick_rooted (j := j) (T := T s) (m := .inl true)
        (by simp [Refresh.menu]) (by simp [portPoint,pickSites])
    have hk : k ∈ retainedPool s := (mem_filter.mp hp).2
    exact rooted_tip w s k.1.val k.2.val (by omega) (mem_filter.mp hk).2.1
  obtain ⟨m,hm,hy⟩ := mem_biUnion.mp h
  exact pick_rooted hm hy

#print axioms density_nn
#print axioms density_support
#print axioms density_late
#print axioms density_rooted
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
