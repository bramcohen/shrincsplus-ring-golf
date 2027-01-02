import Uniform2752LargeFirstReadOrdinaryMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff
namespace Board

def pointMenu (w : Path) (j s : ℕ) (K : Consts) (T : Terms) (P : ℕ → ℚ)
    (a : ℕ × ℕ → ℚ) (v : ℚ) : Prop :=
  ∀ R, (∑ m ∈ Refresh.menu w j s T, if R ⊆ pickSites w s m then
    pricePick K T m * ∏ u ∈ pickSites w s m, P u.1 else 0) ≤ v * ∏ u ∈ R, a u

variable {H N : Type} {h : ℕ} {t : Timeline} {c : Change} [DecidableEq H] [DecidableEq N]
    (w : Path) (j : ℕ) (U : Finset ℕ) (K : Consts) (T : ℕ → Terms)
local notation "B" => pool w U j T
local notation "X" => Board t c H (Keys B) N h

theorem point_menu (k : Fin 3) (s : ↥U)
    (p α : X → ℚ) (P : ℕ → ℚ) (a : ℕ × ℕ → ℚ) (v : ℚ)
    (hp : ∀ z, 0 ≤ p z) (ha : ∀ z, 0 ≤ α z) (hv : 0 ≤ v) (nn : ∀ i, 0 ≤ P i)
    (bound : ∀ i : Keys B, 7-k.val ≤ i.val.1 → p (paid i) ≤ P i.val.1)
    (eq : ∀ i : Keys B, α (paid i) = a i.val)
    (ord : pointMenu w j s.val K (T s.val) P a v) (J : Finset X) :
    (∑ m ∈ Refresh.menu w j s.val (T s.val), if J ⊆ ordinary B (pickSites w s.val m) then
      ordinaryWeight k w K T U s m * Donor.plain p (ordinary B (pickSites w s.val m))
      else 0) ≤ v * ∏ z ∈ J, α z := by
  refine ordinary_menu _ _ _ p α (fun u => P u.1) a v ?_
    (fun m _ => ordinary_nn k w K T U s m) hp ha hv ?_ eq ?_ J
  · intro m hm u hu
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr ⟨m,hm,hu⟩⟩
  · intro m _ nz i hi
    have live : paidLive k w s.val m := by
      by_contra no
      exact nz (if_neg no)
    exact bound i (live _ hi)
  intro R
  refine le_trans ?_ (ord R)
  refine sum_le_sum fun m _ => ?_
  split
  · refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => nn _)
    unfold ordinaryWeight
    split
    · exact le_rfl
    exact pricePick_nonneg ..
  exact le_rfl

#print axioms point_menu
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
