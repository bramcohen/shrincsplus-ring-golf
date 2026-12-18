import Uniform2754HighEndpointReturnUpper
import Uniform2754HighEndpointReach
/-! Returns priced at the review's alias weight. aliasWeight y = v(y)/1024 with
v(y) = 1024 >> (1 + bitlen d), d = min(y, 1024-y), v = 0 for d ≥ 512, exactly as in
Uniform2754HighEndpointMarkerExact.py `arcs()` (and deep_alias.py `alias`). Under Reach the
returnPin factor of each return is at most aliasWeight of its level-10 landing. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def aliasWeight (y : ℤ) : ℚ :=
  if (min y (1024-y)).toNat < 512 then 1/2^(1+Nat.size (min y (1024-y)).toNat) else 0

theorem pinAlias {i : ℕ} {x y : ℤ} (hi : i < 10) (y0 : 0 ≤ y) (y1 : y ≤ 1024)
    (side : x = 0 ∨ x = size i)
    (r : (x = 0 → 1024 - y < size (9-i)) ∧ (x = size i → y < size (9-i))) :
    (1/2^(min 11 (10-i)) : ℚ) ≤ aliasWeight y := by
  have sz : size (9-i) = ((2^(9-i) : ℕ) : ℤ) := by simp [size]
  have p9 : 2^(9-i) ≤ 512 := by
    calc 2^(9-i) ≤ 2^9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
  have hd : (min y (1024-y)).toNat < 2^(9-i) := by
    rcases side with s|s
    · have := r.1 s
      rw [sz] at this
      omega
    · have := r.2 s
      rw [sz] at this
      omega
  have hs : Nat.size (min y (1024-y)).toNat ≤ 9-i := Nat.size_le.mpr hd
  unfold aliasWeight
  rw [if_pos (by omega), show min 11 (10-i) = 10-i by omega]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {n j h : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)

/-- Population.upper with every listed return charged its review alias weight. -/
theorem Population.upperAlias {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (hh : h ≤ 11) (last : j+h ≤ 46) (hb : history v.H b) (e : realization k x j h b xs)
    (ys : List (Cover.Mark (Fin n))) (sub : ∀ y ∈ ys, y ∈ xs)
    (S : Finset (Fin n)) (hS : S ⊆ owners ys) (z₂ : Fin n → Cover.Mark (Fin n))
    (m₂ : ∀ a ∈ S, z₂ a ∈ ys ∧ (z₂ a).key = a) (l : ∀ a ∈ S, (heads ys a).i < (z₂ a).i) :
    probability (fun a => history v.H a ∧ shape k (Event.path k x) j ys a) ≤
      probability (history v.H) * sizeFactor xs.length * (∏ a ∈ owners ys, v.unit a) *
        ∏ a ∈ S, aliasWeight (z₂ a).x := by
  refine (v.upperReturn hh last hb e ys sub S hS z₂ m₂ (fun a ha => (l a ha).le)).trans ?_
  have nn : 0 ≤ probability (history v.H) * sizeFactor xs.length * ∏ a ∈ owners ys, v.unit a := by
    have pos : 0 ≤ sizeFactor xs.length := by unfold sizeFactor; split <;> norm_num
    refine mul_nonneg (mul_nonneg (probNN _) pos) (prod_nonneg fun a _ => ?_)
    unfold Population.unit Population.base datedRate
    have : (0:ℚ) ≤ degreeScale k.val (j+1) := le_trans (by norm_num) (le_max_left ..)
    split_ifs <;> positivity
  apply mul_le_mul_of_nonneg_left _ nn
  apply prod_le_prod (fun _ _ => by positivity)
  intro a ha
  obtain ⟨inH,kh,_⟩ := headSpec a (hS ha)
  have u := (Cover.Band.Trail.after _ e _ (sub _ inH)).1.2
  have w := (Cover.Band.Trail.after _ e _ (sub _ (m₂ a ha).1)).1
  have hi : (z₂ a).i < h := w.1
  have w₂ := w.2
  rw [(m₂ a ha).2] at w₂
  rw [kh] at u
  obtain ⟨ten,side⟩ := Cover.reuse u w₂ (l a ha) (by omega)
  have r := Cover.reach u w₂ (l a ha) ten
  rw [ten]
  exact pinAlias (by have := l a ha; omega) w₂.1 (by have := w₂.2.1; rw [ten] at this; exact this)
    side r
#print axioms Population.upperAlias
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
