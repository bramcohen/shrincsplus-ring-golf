import Uniform2754OrdinaryHistoryBucket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000


section
def timedUnits (a t r : ℕ) (m : Bool) :=
  if 4*a+15 ≤ t then 1
  else if a ≤ 6 then 2*premium r m
  else cohort a t (if r=4 then 4 else 2)

def timedRate (b t : ℕ) : Status → ℚ
  | .pending => 1/2048
  | .centered => siteRate (t-4*b)
  | .released a _ r m => (timedUnits a t r m:ℚ)/2048

theorem timedBound (a b i t r : ℕ) (m : Bool) (hi : i < 4) (hr : r=1 ∨ r=2 ∨ r=4)
    (_ht : 29 ≤ t) :
    ageRate b t (.released a i r m) ≤ timedRate b t (.released a i r m) := by
  rw [timedRate,timedUnits]
  split
  · apply (cohortBound a b t i r m hi (by omega)).trans
    rw [clusterMature (by omega)]
  split
  · exact premiumCap _ _ _ hr
  apply (cohortBound a b t i r m hi (by omega)).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cohortTwo _ _ _ hr)) (by positivity)

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem timedStart {b i j z : ℕ} (hu : Width u) (old : Paired.History p key w Z z N v)
    (l : 28 ≤ i) (r : i < 36) (small : j ≤ 8) :
    startCost u b i j v ≤ timedRate b (i+1+j) v := by
  apply (startAge hu l r small v).trans
  cases v with
  | pending | centered => exact le_rfl
  | released a i rad m =>
    obtain ⟨_,_,hi,hr,_⟩ := old.2
    exact timedBound _ _ _ _ _ _ hi hr.1 (by omega)
end

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

def timedPair (v : Status) : Option Wide.Ticket → Option Wide.Ticket → Bool → ℚ
  | none,none => basicWeight v 1
  | none,some c => fee (32+c.d.val) c.j (options 8 c.j c.n) (timedRate 8 (32+c.d.val+1+c.j) v)
  | some t,o => chain (28+t.d.val) t.j (options 8 t.j t.n) (timedRate 7 (28+t.d.val+1+t.j) v) o

def timedScore (_u : ℕ) (v : Status) (d : Fin 4) (far : Bool) (n : ℕ)
    (o : Option Wide.Ticket) (y : Bool) :=
  ∑ j ∈ depths far n,chain (28+d.val) j (allowed far j n)
    (timedRate 7 (28+d.val+1+j) v) o y

def timedRoot (_u : ℕ) (v : Status) (d : Fin 4) (o : Option Wide.Ticket) (y : Bool) :=
  chain (28+d.val) 0 {0} (timedRate 7 (28+d.val+1+0) v) o y

def timedRates {H : Type} [DecidableEq H] (U : Finset H) (v : H → Status) (_u : ℕ)
    (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) :=
  if j ∈ U then B j (o.2 j) else timedPair (v j) (o.1 j) (o.2 j)

theorem pairTimed {z : ℕ} (hu : Width u) (old : Paired.History p key w Z z N v) (t o : Option Wide.Ticket) (y : Bool) :
    pairRate v u t o y ≤ timedPair v t o y := by
  cases t with
  | none =>
    cases o with
    | none => exact le_rfl
    | some c => exact feeMono (timedStart (b:=8) (i:=32+c.d.val) hu old (by omega)
        (by omega) c.small) _ _ _ _
  | some c => exact chainMono (timedStart (b:=7) (i:=28+c.d.val) hu old (by omega)
      (by omega) c.small) _ _ _ _ _

theorem allRatesTimed {z : ℕ} {H : Type} [DecidableEq H] (hu : Width u) (U : Finset H)
    (v : H → Status) (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) (y : Bool)
    (old : Paired.History p key w Z z N (v j)) :
    preciseRates U v u B o j y ≤ timedRates U v u B o j y := by
  unfold preciseRates timedRates
  split
  · exact le_rfl
  exact pairTimed hu old ..

theorem timedScoreInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,scoreHit (p a) w d far n)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * timedScore u v d far n o y) := by
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  refine raiseInput (scoreInput hu hw old sub group o hit) (fun y => mul_le_mul_of_nonneg_left ?_ low)
  apply sum_le_sum
  intro j hj
  have sm := (mem_Icc.mp (mem_filter.mp hj).1).2
  exact chainMono (timedStart (b:=7) (i:=28+d.val) hu old (by omega) (by omega) sm) _ _ _ _ _

theorem timedRootInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,markAt (p a) w (28+d.val) 0 0)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * timedRoot u v d o y) := by
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  refine raiseInput (rootInput hu hw old sub group o hit) (fun y => mul_le_mul_of_nonneg_left ?_ low)
  exact chainMono (timedStart (b:=7) (i:=28+d.val) (j:=0) hu old (by omega) (by omega)
    (by decide)) _ _ _ _ _
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
