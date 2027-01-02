import Uniform2754OrdinaryHistoryAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
def agedPair (v : Status) : Option Wide.Ticket → Option Wide.Ticket → Bool → ℚ
  | none,none => basicWeight v 1
  | none,some c => fee (32+c.d.val) c.j (options 8 c.j c.n) (ageRate 8 (32+c.d.val+1+c.j) v)
  | some t,o => chain (28+t.d.val) t.j (options 8 t.j t.n) (ageRate 7 (28+t.d.val+1+t.j) v) o

def agedScore (_u : ℕ) (v : Status) (d : Fin 4) (far : Bool) (n : ℕ)
    (o : Option Wide.Ticket) (y : Bool) :=
  ∑ j ∈ depths far n,chain (28+d.val) j (allowed far j n)
    (ageRate 7 (28+d.val+1+j) v) o y

def agedRoot (_u : ℕ) (v : Status) (d : Fin 4) (o : Option Wide.Ticket) (y : Bool) :=
  chain (28+d.val) 0 {0} (ageRate 7 (28+d.val+1+0) v) o y

def agedRates {H : Type} [DecidableEq H] (U : Finset H) (v : H → Status) (_u : ℕ)
    (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) :=
  if j ∈ U then B j (o.2 j) else agedPair (v j) (o.1 j) (o.2 j)

theorem pairAge {u : ℕ} (hu : Width u) (v : Status) (t o : Option Wide.Ticket) (y : Bool) :
    pairRate v u t o y ≤ agedPair v t o y := by
  cases t with
  | none =>
    cases o with
    | none => exact le_rfl
    | some c => exact feeMono (startAge (b:=8) (i:=32+c.d.val) hu (by omega)
        (by omega) c.small v) _ _ _ _
  | some c => exact chainMono (startAge (b:=7) (i:=28+c.d.val) hu (by omega)
      (by omega) c.small v) _ _ _ _ _

theorem allRatesAge {u : ℕ} {H : Type} [DecidableEq H] (hu : Width u) (U : Finset H)
    (v : H → Status) (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) (y : Bool) :
    preciseRates U v u B o j y ≤ agedRates U v u B o j y := by
  unfold preciseRates agedRates
  split
  · exact le_rfl
  exact pairAge hu ..

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem agedScoreInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,scoreHit (p a) w d far n)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * agedScore u v d far n o y) := by
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  refine raiseInput (scoreInput hu hw old sub group o hit) (fun y => mul_le_mul_of_nonneg_left ?_ low)
  apply sum_le_sum
  intro j hj
  have sm := (mem_Icc.mp (mem_filter.mp hj).1).2
  exact chainMono (startAge (b:=7) (i:=28+d.val) hu (by omega) (by omega) sm v) _ _ _ _ _

theorem agedRootInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,markAt (p a) w (28+d.val) 0 0)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * agedRoot u v d o y) := by
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  refine raiseInput (rootInput hu hw old sub group o hit) (fun y => mul_le_mul_of_nonneg_left ?_ low)
  exact chainMono (startAge (b:=7) (i:=28+d.val) (j:=0) hu (by omega) (by omega)
    (by decide) v) _ _ _ _ _

#print axioms allRatesAge
#print axioms agedScoreInput
#print axioms agedRootInput
end

/-- Upper envelope for a cohort with unknown release slot in [0,3]. -/
def cohort (a t r : ℕ) :=
  firstCharge r (t-(4*a+4)) (t-(4*a+1))

theorem cohortBound (a b t i r : ℕ) (m : Bool) (hi : i < 4) (hr : 0 < r) :
    ageRate b t (.released a i r m) ≤ (cohort a t r:ℚ)/2048 := by
  unfold ageRate
  dsimp
  apply le_trans (b:=((firstCharge r (t-(4*a+i+1)) (t-(4*a+i+1)):ℕ):ℚ)/2048)
  · have hp : 1 ≤ (prepaid r m : ℚ) := by
      norm_cast
      unfold prepaid
      split <;> omega
    exact div_le_self (by positivity) hp
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  unfold cohort firstCharge
  split_ifs <;> first | exact Nat.zero_le _ | omega | exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cohortFee (a i r : ℕ) (m : Bool) (hi : i < 4) (hr : 0 < r)
    (c : Wide.Ticket) (y : Bool) :
    agedPair (.released a i r m) none (some c) y ≤
      fee (32+c.d.val) c.j (options 8 c.j c.n)
        ((cohort a (32+c.d.val+1+c.j) r:ℚ)/2048) y :=
  feeMono (cohortBound a 8 _ i r m hi hr) _ _ _ _

theorem feeZero (i j : ℕ) (D : Finset ℤ) (y : Bool) :
    fee i j D 0 y = 0 := by
  unfold fee
  split_ifs <;> simp [reused, Full2754.Positive.reused]

theorem ticketAgeCut (a i r : ℕ) (m : Bool) (c : Wide.Ticket)
    (h : 32+c.d.val+c.j < 4*a+i+minimumAge r) (y : Bool) :
    agedPair (.released a i r m) none (some c) y = 0 := by
  rw [agedPair,ageZero (by omega),feeZero]

theorem ticketScoreCut (i r : ℕ) (m : Bool) (c : Wide.Ticket)
    (hx : (options 8 c.j c.n).Nonempty)
    (h : 2^(10-(minimumAge r+i-(4+c.d.val))) - 2 < c.n) (y : Bool) :
    agedPair (.released 7 i r m) none (some c) y = 0 := by
  apply ticketAgeCut
  obtain ⟨x,hx⟩ := hx
  have w := (mem_filter.mp hx).2
  change Wave.amount 512 10 c.j x - 2 = c.n at w
  have := c.small
  have hw := Wave.widthLimit 512 10 c.j x (by omega)
  by_contra! e
  have hl : 2^(10-c.j) ≤ 2^(10-(minimumAge r+i-(4+c.d.val))) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem ordinaryCut (i : ℕ) (m : Bool) (c : Wide.Ticket)
    (hx : (options 8 c.j c.n).Nonempty)
    (h : 2^(4+c.d.val) - 2 < c.n) (y : Bool) :
    agedPair (.released 7 i 1 m) none (some c) y = 0 := by
  apply ticketScoreCut _ _ _ _ hx
  have e : minimumAge 1 = 10 := rfl
  have l : 2^(10-(minimumAge 1+i-(4+c.d.val))) ≤ 2^(4+c.d.val) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms cohortFee
#print axioms ticketScoreCut
#print axioms ordinaryCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
