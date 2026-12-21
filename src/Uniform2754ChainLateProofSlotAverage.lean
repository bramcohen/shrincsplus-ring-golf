import Uniform2754ChainLateProofTraceStale

/-! Bound the sum over any subset of the uncounted lanes. This also
covers the second member of an ordered pair after excluding the first. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def slotAverage (size stale : ℕ) (old new : ℚ) :=
  if size ≤ stale then old else
    ((stale:ℚ)*old + ((size-stale:ℕ):ℚ)*new) / size

theorem slot_sum (S E : Finset (Fin n)) {cap : ℕ} (bound : (S ∩ E).card ≤ cap)
    {old new : ℚ} (le : new ≤ old) :
    (∑ i ∈ S, if i ∈ E then old else new) ≤
      (S.card:ℚ) * slotAverage S.card cap old new := by
  unfold slotAverage
  split
  next small =>
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ => by split <;> first | exact le | exact le_rfl
  next large =>
    have pos : 0 < (S.card:ℚ) := by exact_mod_cast (show 0 < S.card by omega)
    rw [mul_div_cancel₀ _ pos.ne']
    have e (i : Fin n) : (if i ∈ E then old else new) =
        new + (if i ∈ E then old-new else 0) := by
      split <;> ring
    have eq : S.filter (fun i => i ∈ E) = S ∩ E := by ext; simp
    simp_rw [e]
    rw [sum_add_distrib,←sum_filter,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_sub (by omega : cap ≤ S.card)]
    have mono := mul_le_mul_of_nonneg_right
      (show ((S ∩ E).card:ℚ) ≤ cap by exact_mod_cast bound) (sub_nonneg.mpr le)
    linarith only [mono]

theorem uncounted_sum (plan : admissibleStops k x y a r) {l t : ℕ}
    (lo : l ≤ t) (hi : t ≤ j) (S : Finset (Fin n)) (unused : Disjoint S (counted k x y a l t))
    {old new : ℚ} (le : new ≤ old) :
    (∑ i ∈ S, if i ∈ counted k x y a 0 t then old else new) ≤
      (S.card:ℚ) * slotAverage S.card
        (bucketLimit n ((counted k x y a 0 l).card - (occupied k x y a l).card)) old new := by
  refine slot_sum _ _ (le_trans (card_le_card ?_) (stale_bound plan lo hi)) le
  intro i h
  obtain ⟨mem,ever⟩ := mem_inter.mp h
  exact mem_sdiff.mpr ⟨ever,disjoint_left.mp unused mem⟩

theorem slotAverage_nn (size cap : ℕ) {old new : ℚ} (nn : 0 ≤ new) (le : new ≤ old) :
    0 ≤ slotAverage size cap old new := by
  have := nn.trans le
  unfold slotAverage
  split <;> positivity

theorem ordered_sum (S E : Finset (Fin n)) {cap : ℕ} (bound : (S ∩ E).card ≤ cap)
    {a b c d : ℚ} (ab : b ≤ a) (cd : d ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (∑ i ∈ S, (if i ∈ E then a else b) *
      ∑ l ∈ S.erase i, if l ∈ E then c else d) ≤
      (S.card * slotAverage S.card cap a b) *
      (((S.card-1:ℕ):ℚ) * slotAverage (S.card-1) cap c d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (slot_sum S E bound ab)
    (mul_nonneg (Nat.cast_nonneg _) (slotAverage_nn _ _ hd cd)))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have sub : S.erase i ∩ E ⊆ S ∩ E := by
    intro l m
    obtain ⟨h,e⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨(mem_erase.mp h).2,e⟩
  have estimate := slot_sum _ _ ((card_le_card sub).trans bound) cd
  rw [card_erase_of_mem hi] at estimate
  apply mul_le_mul_of_nonneg_left estimate
  split
  · exact hb.trans ab
  · exact hb

#print axioms uncounted_sum
#print axioms ordered_sum
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
