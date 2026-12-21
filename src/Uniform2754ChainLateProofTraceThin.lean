import Uniform2754ChainCompactWindowMultiplicity

/-! Thin a set of centered lanes while retaining the identities of lanes with
rank masks. Anonymous survivors contribute a single binomial coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal
noncomputable section
variable {n : ℕ}

def thinWeight (total live keep i : ℕ) : ℚ :=
  if keep ≤ i ∧ i-keep ≤ total-live then ((total-live).choose (i-keep) : ℚ) else 0

theorem thinShift {total live keep : ℕ} (h : keep ≤ live) (l : live ≤ total)
    (f : ℕ → ℚ) :
    (∑ j ∈ range (total-live+1), ((total-live).choose j : ℚ) * f (keep+j)) =
      ∑ i ∈ range (total+1), thinWeight total live keep i * f i := by
  unfold thinWeight
  simp only [ite_mul,zero_mul,←sum_filter]
  refine sum_bij (fun j _ => keep+j) ?_ ?_ ?_ ?_
  · intro j m
    rw [mem_range] at m
    rw [mem_filter,mem_range]
    omega
  · intro i _ j _ e
    exact Nat.add_left_cancel e
  · intro i m
    rw [mem_filter,mem_range] at m
    exact ⟨i-keep,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel_left]

theorem thinSum (C L : Finset (Fin n)) (sub : L ⊆ C) (f : Finset (Fin n) → ℕ → ℚ) :
    (∑ S ∈ C.powerset, f (S ∩ L) S.card) =
      ∑ i ∈ range (C.card+1), ∑ K ∈ L.powerset, thinWeight C.card L.card K.card i * f K i := by
  have dis : Disjoint L (C \ L) := by
    rw [disjoint_left]
    exact fun _ h g => (mem_sdiff.mp g).2 h
  have split := combine L (C \ L) dis (fun S => f (S ∩ L) S.card)
  rw [union_sdiff_of_subset sub] at split
  rw [split,sum_comm (s:=range (C.card+1))]
  apply sum_congr rfl
  intro K hk
  have ks := mem_powerset.mp hk
  rw [←thinShift (card_le_card ks) (card_le_card sub) (f K)]
  have byCard := bySize (C \ L) (fun j => f K (K.card+j))
  rw [card_sdiff_of_subset sub] at byCard
  rw [←byCard]
  apply sum_congr rfl
  intro A ha
  have asub := mem_powerset.mp ha
  have eq : (K ∪ A) ∩ L = K := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun m => m.1.resolve_right (fun e => (mem_sdiff.mp (asub e)).2 m.2),
      fun m => ⟨.inl m,ks m⟩⟩
  rw [eq,card_union_of_disjoint (dis.mono ks asub)]


/-- The binomial draw of the survivor count followed by the conditional
choice of marked survivors gives the same weight as independent thinning. -/
theorem thinAverage (C L : Finset (Fin n)) (sub : L ⊆ C) (f : Finset (Fin n) → ℕ → ℚ) :
    (∑ S ∈ C.powerset, f (S ∩ L) S.card) / (2:ℚ)^C.card =
      ∑ i ∈ range (C.card+1), ∑ K ∈ L.powerset,
        ((C.card.choose i:ℚ) / 2^C.card) *
          (thinWeight C.card L.card K.card i / (C.card.choose i:ℚ)) * f K i := by
  rw [thinSum C L sub,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  have h := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  have ne : (C.card.choose i:ℚ) ≠ 0 := by exact_mod_cast h.ne'
  apply sum_congr rfl
  intro K _
  rw [←div_eq_mul_inv,div_mul_div_comm,mul_comm ((2:ℚ)^C.card),mul_div_mul_left _ _ ne,div_mul_eq_mul_div]

#print axioms thinSum
#print axioms thinAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
