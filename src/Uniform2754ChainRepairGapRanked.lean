import Uniform2754ChainRepairGapPinned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
open Cut
namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
    {k : Fin 3} {z : Core k} {T : Tail H} {Y : Bill H}
theorem rankSum (hb : b≤11) (o : Ranked k z b T Y) (d : Bool) :
    (∑ a : H → Core k, avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false)) ≤
      (2:ℚ)^(44*Fintype.card H) *
        numerator (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Y) := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet (routeOf k) (routeOf k z) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (routeOf k (a j)).site 0=(routeOf k z).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false))
    (fun a => div_nonneg (sum_nonneg fun _ _ => positiveAt _ _ _ o.low ..) (by positivity))).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  let r : Ranks H := (fun i _ => ⟨0,(Paths.limits i.val).1⟩,fun i => ⟨0,(Paths.limits i.val).1⟩)
  have t := pinned hb o d b le_rfl false false r
  rw [Nat.sub_self] at t
  have e := t _ _ _ _ (root z K)
  rw [exactRoot,mul_assoc] at e
  simp only [entered,clampZero] at e;exact e


theorem rankCost (hb : b≤11) (o : Ranked k z b T Y) (d : Bool)
    (Z : Bill H) (h : ∀ i g, Limit4 b g → Y i g ≤ Z i g) :
    avg (fun a : H → Core k => avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 T false)) ≤
      normalized (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Z) := by
  rw [avg,Fintype.card_fun,coreSize k,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_pow,←pow_mul]
  apply le_trans (div_le_div_of_nonneg_right (rankSum hb o d) (by positivity))
  rw [mul_comm ((Event.width k:ℚ)^_),mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact move _ _ _ h b le_rfl _ _ _ (by rw [Nat.sub_self];exact initial K)

theorem assembleRanks (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence)
    {T : Core k → Tail (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : avg (fun z => avg (fun a => avg (observedAt k n P z a))) ≤
      avg (fun z => avg (fun a : Fin n → Core k =>
        avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 (T z) false))))
    (o : ∀ z, Ranked k z b (T z) (Y z))
    (projection : ∀ z : Core k, ∀ d j g,
      Limit4 b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
    (t : Table (Event.width k) b U Q) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u false (owner u b x (U x))
  have hb : b≤11 := by omega
  have v (d : Bool) : occurrenceCost P k n ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    rw [rearrange]
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    exact h.trans (avgMono fun z => rankCost hb (o z) d _ (projection z d))
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))



#print axioms assembleRanks
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
