import Alias29ContactsPairCutSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ} {k : Fin 3}
  {z : Core k} {F : Fee H} {Y : Bill H}
def owner (u b : ℕ) (x : Coin) (Y : Bill H) : Quotes H :=
  fun c => unfoldTo u b x Y (b-c)

theorem rootSum (hb : b≤11) (o : Offer k z b F Y) (d : Bool) :
    (∑ a : H → Core k, priceTo (routeOf k z) b F b false (routeOf k ∘ a)) ≤
      (2:ℚ)^(44*Fintype.card H) *
        numerator (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Y) := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet (routeOf k) (routeOf k z) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (routeOf k (a j)).site 0=(routeOf k z).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => priceTo (routeOf k z) b F b false (routeOf k ∘ a))
    (fun a => priceToPos _ _ o.low _ _ _)).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  have t := sweepTo hb o d b le_rfl false false
  rw [Nat.sub_self] at t
  have e := t _ _ _ (fun _ x _ => by rw [(canonical k).1];exact x.1.isLt)
    (rootHistory _ _ _ (widthOK k) (canonical k) K)
  rw [exactRoot,mul_assoc] at e
  exact e

theorem initial (K : Finset H) : Restrict 0 (rootGroup K) := by
  constructor
  · intro j;unfold rootGroup;split <;> trivial
  intro j l _ _ h
  unfold rootGroup at h
  split at h <;> exact (h rfl).elim

theorem move (u : ℕ) (x : Coin) (Z : Bill H)
    (h : ∀ i g, Restrict b g → Y i g ≤ Z i g)
    (n : ℕ) (hn : n≤b) (i j : Bool) (g : H → Status) (h0 : Restrict (b-n) g) :
    unfoldTo u b x Y n i j g ≤ unfoldTo u b x Z n i j g := by
  induction n generalizing i j g with
  | zero => exact h _ _ h0
  | succ n ih =>
    rw [unfoldTo,unfoldTo]
    apply reachable _ _ _ _ _ _ h0
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)

theorem rootCost (hb : b≤11) (o : Offer k z b F Y) (d : Bool)
    (Z : Bill H) (h : ∀ i g, Restrict b g → Y i g ≤ Z i g) :
    avg (fun a : H → Core k => priceTo (routeOf k z) b F b false (routeOf k ∘ a)) ≤
      normalized (Event.width k) false (owner (Event.width k) b (takeChanges (z.2,d)) Z) := by
  rw [avg,Fintype.card_fun,coreSize k,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_pow,←pow_mul]
  apply le_trans (div_le_div_of_nonneg_right (rootSum hb o d) (by positivity))
  rw [mul_comm ((Event.width k:ℚ)^_),mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact move _ _ _ h b le_rfl _ _ _ (by rw [Nat.sub_self];exact initial K)
#print axioms rootCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
