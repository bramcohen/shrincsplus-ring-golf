import Uniform2754HighSourceOrderedEventSetRec
import Uniform2754HighSourceOrderedEventCoverChain
/-!
The linear bound for the exact set recursion.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

`Gs q r t = sum over s in [t, 47) of q r s`.  Doubling is a bijection of `Site`, so `|kids Y| >= |Y|` for every set `Y` (`card_le_kids`).  With `Gs t <= 1` at every date,
`Vrec q r n t Y <= (Gs t)^|Y|` when `t + n = 46` (`Vrec_le_G`), by
`sum over A subset of K of w^|A| G'^(|K|-|A|) = (w + G')^|K| <= (w + G')^|Y|` (`Finset.sum_pow_mul_eq_add_pow`).  No geometry; holds for every set, merged roots and coincident children included.
`setrec_G` : `BoxIH (Cls t) (all of Y Joined (46-t) at t) (Gs t ^ |Y|)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

def Gs (q : ℚ) (r : ℕ → ℚ) (t : ℕ) : ℚ := ∑ s ∈ Finset.Ico t 47, q * r s

theorem Gs_nonneg (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t) (t : ℕ) :
    0 ≤ Gs q r t :=
  Finset.sum_nonneg fun s _ => mul_nonneg hq (hr s)

theorem Gs_succ (q : ℚ) (r : ℕ → ℚ) (t : ℕ) (ht : t < 47) :
    Gs q r t = q * r t + Gs q r (t + 1) := by
  unfold Gs
  exact Finset.sum_eq_sum_Ico_succ_bot ht _

theorem Gs_last (q : ℚ) (r : ℕ → ℚ) : Gs q r 46 = q * r 46 := by
  unfold Gs
  simp

theorem card_le_kids (Y : Finset Site) : Y.card ≤ (kids Y).card := by
  refine Finset.card_le_card_of_injOn (fun x => step x false) ?_ ?_
  · intro x hx
    exact (Finset.mem_coe.mpr ((mem_kids Y _).mpr ⟨x, hx, false, rfl⟩))
  · intro x _ y _ h
    have h' : (2 * x.val) % 2049 = (2 * y.val) % 2049 := by
      have := congrArg Fin.val h
      simpa [step] using this
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    omega

theorem Vrec_le_G (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hG : ∀ t, t ≤ 46 → Gs q r t ≤ 1) :
    ∀ n t (Y : Finset Site), t + n = 46 → Vrec q r n t Y ≤ Gs q r t ^ Y.card := by
  intro n
  induction n with
  | zero =>
    intro t Y ht
    have : t = 46 := by omega
    subst this
    rw [Gs_last]
    exact le_rfl
  | succ n ih =>
    intro t Y ht
    have hw : 0 ≤ q * r t := mul_nonneg hq (hr t)
    have hG' : 0 ≤ Gs q r (t + 1) := Gs_nonneg q hq r hr _
    set K := kids Y with hK
    have h1 : Vrec q r (n + 1) t Y ≤
        ∑ A ∈ K.powerset, (q * r t) ^ A.card * Gs q r (t + 1) ^ (K.card - A.card) := by
      show ∑ A ∈ K.powerset, (q * r t) ^ A.card * Vrec q r n (t + 1) (K \ A) ≤ _
      refine Finset.sum_le_sum fun A hA => ?_
      have hsub : A ⊆ K := Finset.mem_powerset.mp hA
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      have e : (K \ A).card = K.card - A.card := by omega
      have := ih (t + 1) (K \ A) (by omega)
      rw [e] at this
      exact mul_le_mul_of_nonneg_left this (pow_nonneg hw _)
    rw [Finset.sum_pow_mul_eq_add_pow] at h1
    have e2 : q * r t + Gs q r (t + 1) = Gs q r t := (Gs_succ q r t (by omega)).symm
    rw [e2] at h1
    refine le_trans h1 ?_
    exact pow_le_pow_of_le_one (by rw [← e2]; exact add_nonneg hw hG') (hG t (by omega))
      (card_le_kids Y)

theorem setrec_G (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hG : ∀ t, t ≤ 46 → Gs (q : ℚ) r t ≤ 1)
    (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t H, Cls t H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (t + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ t H, Cls t H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date)
    (t : ℕ) (ht : t ≤ 46) (Y : Finset Site) :
    BoxIH (Cls t) (fun b : Bucket q => ∀ x ∈ Y, Joined (Event.tapes k b) (46 - t) t x)
      (fun _ => Gs (q : ℚ) r t ^ Y.card) :=
  boxIH_mono (setrec k r hr Cls hcls hleaf (46 - t) t Y) fun H _ =>
    Vrec_le_G (q : ℚ) (Nat.cast_nonneg _) r hr hG (46 - t) t Y (by omega)

#print axioms setrec_G
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
