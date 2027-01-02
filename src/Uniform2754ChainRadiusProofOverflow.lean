import Uniform2754ChainRadiusProofForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}


namespace Duty
abbrev Ticks := Mask → ℕ → ℕ → ℕ
def tickStack (scale : ℕ) (f : Ticks) : Stack :=
  fun m a s => (f m a s : ℚ) / scale

def IntegerChecks (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (scale : ℕ) (f : Ticks) :=
  ∀ m ∈ Paired.Duty.selected d incoming first,
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let r := Paired.picked y
      ∃ M : Mask → Summary8 → ℕ,
        (∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
          priceRow (Event.width i) d m g r v x * scale ≤ (M v x : ℚ)) ∧
        forwardingTotal (tenFrequency d g r) M ≤ f m (Paired.tagOf l r) (Paired.stays r)

theorem integerStackBound (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {f : Ticks} {scale : ℕ}
    (hs : 0 < scale) (cert : IntegerChecks i d g p incoming first scale f) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first (tickStack scale f) := by
  apply radiusStackBound lim h hp
  intro m hm
  refine ⟨fun _ _ => by unfold tickStack; positivity, ?_⟩
  intro x l a y eq low
  obtain ⟨M,pay,total⟩ := cert m hm x a y eq low
  refine le_trans (integerBound _ h.fit.ready scale hs M pay) ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr total) (by positivity)

#print axioms integerStackBound
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

def overflow (prior : Bool) (g : Fin n → Status) (r : Fin n → Choice) (a : ℕ) :=
  prior || decide (8 < Paired.History2754Arrival.count g r) || decide (8 < a)

theorem overflowTrue (prior : Bool) (a : ℕ) :
    overflow prior g r a = true ↔
      prior = true ∨ 8 < Paired.History2754Arrival.count g r ∨ 8 < a := by
  simp [overflow,or_assoc]

theorem forced (l : Mask) (a : Paired.Labeling l (Fin n)) (x : Bits 4)
    (y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a)) (I : ℕ)
    (safe : overflow false g (Paired.picked y) I = false) :
    l.card * 2 ≤ Paired.History2754Arrival.count g (Paired.picked y) ∧
    Paired.History2754Arrival.count g (Paired.picked y) < 26 + l.card*2 ∧ I < 26 := by
  have h := (overflowTrue (g:=g) (r:=Paired.picked y) false I).not.mp (by simp [safe])
  exact ⟨obligated y,by omega,by omega⟩

def selectTicks (prior : Bool) (g : Fin n → Status) (r : Fin n → Choice)
    (P : Bool → Mask → Summary8 → ℕ) (side : Bool) (v : Mask) (x : Summary8) :=
  if overflow prior g r (x.1 .count) = side then P side v x else 0

theorem billAdd (freq : Code → ℕ) (cs : List Code) (F G : Summary8 → ℕ) :
    codesBill freq cs (fun x => F x + G x) = codesBill freq cs F + codesBill freq cs G := by
  induction cs generalizing F G with
  | nil => rfl
  | cons c cs ih =>
    simp only [codesBill,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [ih (fun x => F (k • (feature c,feature c)+x)) (fun x => G (k • (feature c,feature c)+x))]
    simp only [Nat.mul_add]

theorem overflowTotal (u : ℕ) (h : Paired.History2754Arrival.domain 7 g)
    (scale : ℕ) (hp : 0 < scale) (prior : Bool) (P : Bool → Mask → Summary8 → ℕ)
    (pay : ∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
      priceRow u d m g r v x * scale ≤ (P (overflow prior g r (x.1 .count)) v x : ℚ)) :
    total8 T u (radiusPrice d m g r) ≤
      ((forwardingTotal (tenFrequency d g r) (selectTicks prior g r P false) +
        forwardingTotal (tenFrequency d g r) (selectTicks prior g r P true) : ℕ) : ℚ) / scale := by
  unfold forwardingTotal
  rw [←sum_add_distrib]
  simp only [←billAdd]
  refine integerBound u h scale hp (fun v x => selectTicks prior g r P false v x +
    selectTicks prior g r P true v x) ?_
  intro v x hx small
  specialize pay v x hx small
  cases e : overflow prior g r (x.1 .count) <;> simpa [selectTicks,e] using pay

#print axioms forced
#print axioms overflowTotal
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
