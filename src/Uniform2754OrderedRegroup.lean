import Uniform2754OrderedFullRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset Paired Paired.Forest.Single.Prefix.Mixed
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (atTime)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000


theorem family_group (s : Status) : grouped 8 false s =
    if s.live then (5,1) else if ageAt 8 s = 4 then (4,1) else (ageAt 8 s,Paired.badge s) := by
  cases s <;> simp [grouped,Status.live,ageAt,Paired.badge]

theorem same_family {a s : Status} (h : familyCode a = familyCode s) :
    grouped 8 false a = grouped 8 false s := by
  obtain ⟨age,h⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨_,h⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨badge,live⟩ := Nat.pair_eq_pair.mp h
  have e : a.live = s.live := by
    cases ea : a.live <;> cases es : s.live <;> simp [ea,es] at live ⊢
  rw [family_group,family_group,age,badge,e]

variable (k : Fin 3) (j m : ℕ) (s : Status)

theorem grouped_higher :
    Beats (ceilingRates k j 36 m familyCode (familyCode s))
      (ceilingRates k j 36 m (grouped 8 false) (grouped 8 false s)) 1 := by
  let B := ceilingRates k j 36 m (grouped 8 false) (grouped 8 false s)
  let P := peak k j 36 m familyCode (familyCode s)
  have nn : Nonnegative B := ratePos ..
  have cap (f : Rates → ℚ) (nonneg : 0 ≤ f B)
      (test : ∀ a, Beats (menuRate k j 36 m a) B (charge a) →
        f (menuRate k j 36 m a) ≤ charge a * f B) : P f ≤ f B := by
    apply Finset.max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact nonneg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hm,e⟩ := mem_filter.mp ha
    by_cases z : charge a = 0
    · rw [z,div_zero];exact nonneg
    have u : 0 < charge a := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm z)
    have b := dominates k j 36 m (grouped 8 false) a hm u
    rw [same_family e] at b
    exact (div_le_iff₀ u).mpr (by rw [mul_comm];exact test a b)
  constructor
  · rw [one_mul];exact cap Rates.selected nn.sel (fun _ h => h.sel)
  · rw [one_mul];exact cap Rates.joins nn.live (fun _ h => h.live)
  · rw [one_mul];exact cap Rates.away nn.away (fun _ h => h.idle)
  rw [one_mul]
  change P Rates.away * (P (fun a => a.away*a.fresh) / P Rates.away) ≤ B.away * B.fresh
  by_cases z : P Rates.away = 0
  · rw [z,zero_mul]; exact mul_nonneg nn.away nn.fresh
  rw [mul_div_cancel₀ _ z]
  exact cap (fun a => a.away*a.fresh) (mul_nonneg nn.away nn.fresh) (fun _ h => h.get)

#print axioms grouped_higher
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
