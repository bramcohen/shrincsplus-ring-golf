import Uniform2754HighSourceOrderedEventSetRecR
import Uniform2754HighSourceOrderedEventNormRec
/-!
The exact normalised recursion with roots (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`PP F roots t = prod over s in [t, 47) of F s ^ |roots s|` : the product price of all roots of dates `>= t`.
`DnR` : the normalised price.  At date `t` with incoming open set `Y`, `Z = Y ∪ roots t`:
* `DnR 0 t Y = (F t)^(-1)^|Y ∩ roots t|`,
* `DnR (n+1) t Y = (F t)^(-|Y ∩ roots t|) * kappa^(-m Z) * sum over A subset of kids Z of pi(A) * DnR n (t+1) (kids Z \ A)`,
  `pi(A) = w^|A| F'^(|K|-|A|) / kappa^|K|`, `kappa = w t + F (t+1)`, `m Z = 2 |Z| - |kids Z|`.
`VrecR_eq_norm` : `VrecR q r roots n t Y = F t ^ |Y| * PP F roots t * DnR n t Y` for `t + n = 46`.

Reading of the two loss factors: a merge of two children costs `kappa^-1` per merged pair (`m Z`); a new root that coincides with an incoming OPEN node costs `(F t)^-1` (the merged requirement is one copy), which in expectation over the cover distribution (the node is open with probability `F t / kappa_(t-1)`) is the `1 / kappa` of the replay class root-vs-vertex.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

/-- The product price of the roots of dates `>= t`. -/
def PP (F : ℕ → ℚ) (roots : ℕ → Finset Site) (t : ℕ) : ℚ :=
  ∏ s ∈ Finset.Ico t 47, F s ^ (roots s).card

theorem PP_succ (F : ℕ → ℚ) (roots : ℕ → Finset Site) (t : ℕ) (ht : t < 47) :
    PP F roots t = F t ^ (roots t).card * PP F roots (t + 1) := by
  unfold PP
  exact Finset.prod_eq_prod_Ico_succ_bot ht _

theorem PP_last (F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    PP F roots 46 = F 46 ^ (roots 46).card := by
  unfold PP
  simp

/-- The normalised price with roots. -/
def DnR (q : ℚ) (r : ℕ → ℚ) (F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => ((F t)⁻¹) ^ (Y ∩ roots t).card
  | n + 1, t, Y => ((F t)⁻¹) ^ (Y ∩ roots t).card *
      (((q * r t + F (t + 1))⁻¹) ^ mrg (Y ∪ roots t) *
      ∑ A ∈ (kids (Y ∪ roots t)).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids (Y ∪ roots t)).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids (Y ∪ roots t)).card) *
          DnR q r F roots n (t + 1) (kids (Y ∪ roots t) \ A))

theorem VrecR_eq_norm (q : ℚ) (r : ℕ → ℚ) (F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (hF46 : F 46 = q * r 46) (hne46 : F 46 ≠ 0)
    (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    (hpos : ∀ t, t < 46 → q * r t + F (t + 1) ≠ 0) :
    ∀ n t (Y : Finset Site), t + n = 46 →
      VrecR q r roots n t Y = F t ^ Y.card * PP F roots t * DnR q r F roots n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y ht
    have h46 : t = 46 := by omega
    subst h46
    have hsum : (Y ∪ roots 46).card + (Y ∩ roots 46).card = Y.card + (roots 46).card :=
      Finset.card_union_add_card_inter Y (roots 46)
    have e : F 46 ^ Y.card * F 46 ^ (roots 46).card * ((F 46)⁻¹) ^ (Y ∩ roots 46).card =
        F 46 ^ (Y ∪ roots 46).card := by
      rw [← pow_add, ← hsum, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne46, one_pow,
        mul_one]
    show (q * r 46) ^ (Y ∪ roots 46).card = _
    rw [PP_last, DnR, ← hF46, ← e]
  | succ n ih =>
    intro t Y ht
    have htl : t < 46 := by omega
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    set κ : ℚ := q * r t + F (t + 1) with hκ
    have hκ0 : κ ≠ 0 := hpos t htl
    have hFt : F t = κ ^ 2 := hF t htl
    have hkle : K.card ≤ 2 * Z.card := card_kids_le Z
    have hm : 2 * Z.card = mrg Z + K.card := by
      show 2 * Z.card = (2 * Z.card - K.card) + K.card
      omega
    have hsum : Z.card + (Y ∩ roots t).card = Y.card + (roots t).card :=
      Finset.card_union_add_card_inter Y (roots t)
    have key : F t ^ Y.card * F t ^ (roots t).card * ((F t)⁻¹) ^ (Y ∩ roots t).card *
        (κ⁻¹) ^ mrg Z = κ ^ K.card := by
      have hFne : F t ≠ 0 := by rw [hFt]; exact pow_ne_zero 2 hκ0
      rw [← pow_add, ← hsum, pow_add, mul_assoc (F t ^ Z.card), ← mul_pow, mul_inv_cancel₀ hFne,
        one_pow, mul_one, hFt, ← pow_mul, hm, pow_add, inv_pow]
      field_simp
    show ∑ A ∈ K.powerset, (q * r t) ^ A.card * VrecR q r roots n (t + 1) (K \ A) = _
    show _ = F t ^ Y.card * PP F roots t * (((F t)⁻¹) ^ (Y ∩ roots t).card *
      ((κ⁻¹) ^ mrg Z * ∑ A ∈ K.powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / κ ^ K.card) *
          DnR q r F roots n (t + 1) (K \ A)))
    rw [PP_succ F roots t (by omega)]
    have e2 : F t ^ Y.card * (F t ^ (roots t).card * PP F roots (t + 1)) *
        (((F t)⁻¹) ^ (Y ∩ roots t).card * ((κ⁻¹) ^ mrg Z * ∑ A ∈ K.powerset,
          ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / κ ^ K.card) *
            DnR q r F roots n (t + 1) (K \ A))) =
        PP F roots (t + 1) * (F t ^ Y.card * F t ^ (roots t).card * ((F t)⁻¹) ^ (Y ∩ roots t).card *
          (κ⁻¹) ^ mrg Z) * ∑ A ∈ K.powerset,
          ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / κ ^ K.card) *
            DnR q r F roots n (t + 1) (K \ A) := by ring
    rw [e2, key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hsub : A ⊆ K := Finset.mem_powerset.mp hA
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    have e : (K \ A).card = K.card - A.card := by omega
    rw [ih (t + 1) (K \ A) (by omega), e]
    have hKne : κ ^ K.card ≠ 0 := pow_ne_zero _ hκ0
    field_simp

#print axioms VrecR_eq_norm
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
