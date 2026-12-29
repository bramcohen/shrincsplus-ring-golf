import Uniform2752ReaderBids
import Uniform2752ReaderSeedFee

/-! Pointwise service budget from ReaderPath §3. The padding test
precedes cache lookup, so even repeated suffix padding earns its fee. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Finset Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Outer.Joint.ExtMeterB.Seed (First J)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

def Bid.lowFee (b : Bid) : ℚ :=
  if b.row = 2 ∨ b.row = 7 ∨ b.row = 8 then b.rate.fee else 0

def Bid.highFee (b : Bid) : ℚ :=
  if b.row = 9 ∨ b.row = 10 then b.rate.fee else 0

def Bid.middleLive (b : Bid) : Bool := b.active && b.row == 1

def middlePrice : ℚ := (1 + 1/2^60) * Uniform2754.Menu.Transport.Probe.ceiling

private theorem table_budget : ∀ j : Fin 14, ∀ l : Bool,
    let b : Bid := ⟨j,l,fun _ => False⟩
    b.lowFee + (if b.middleLive then middlePrice else 0) + b.highFee ≤ b.rate.fee := by
  decide +kernel

variable {sz : ShrincsGolf.Sizes} {K : Type} {n : ℕ}

def IsPad : Snapshot sz K → Prop
  | some ((.ask r _, _), _) => r = padding
  | _ => False

theorem pad_only (s : Snapshot sz K) (h : IsPad s) (c : Proposal sz K) :
    ¬ First s ∧ proposed padding c s = silentBid 6 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact False.elim h
  cases t with
  | done | sign => exact False.elim h
  | ask r k =>
    change r = padding at h
    subst r
    exact ⟨fun hs => seed_ne_padding hs.1 rfl, by simp [proposed, padding_unframed]⟩

def countAt (p : Fin n → Prop) : ℕ := (univ.filter p).card

theorem count_price (p : Fin n → Prop) (x : ℚ) :
    x * (countAt p : ℚ) = ∑ i, if p i then x else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

def pathFee (v : Fin n → Snapshot sz K) (b : Fin n → Bid) : ℚ :=
  floorQ * (J v : ℚ) + (∑ i, (b i).lowFee) +
    middlePrice * countAt (fun i => (b i).middleLive) +
    (∑ i, (b i).highFee) + floorQ * countAt (fun i => IsPad (v i))

theorem path_budget (v : Fin n → Snapshot sz K) (b : Fin n → Bid)
    (seed : ∀ i, First (v i) → b i = silentBid 6)
    (pad : ∀ i, IsPad (v i) → b i = silentBid 6) :
    pathFee v b ≤ ∑ i, (b i).rate.fee := by
  unfold pathFee
  rw [show J v = countAt (fun i => First (v i)) from rfl,
    count_price, count_price, count_price]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : IsPad (v i)
  · rw [if_pos h, if_neg (pad_only (v i) h (fun _ _ _ => silentBid 0)).1, pad i h]
    rw [if_neg (show (silentBid 6).middleLive ≠ true by decide +kernel)]
    change (0:ℚ) + 0 + 0 + 0 + floorQ ≤ floorQ
    simp
  rw [if_neg h, add_zero]
  by_cases f : First (v i)
  · rw [if_pos f, seed i f]
    rw [if_neg (show (silentBid 6).middleLive ≠ true by decide +kernel)]
    change floorQ + 0 + 0 + 0 ≤ floorQ
    simp
  rw [if_neg f, zero_add]
  have htab : (b i).lowFee + (if (b i).middleLive then middlePrice else 0) +
      (b i).highFee ≤ (b i).rate.fee := table_budget (b i).row (b i).active
  by_cases l : (b i).middleLive = true
  · rw [if_pos l] at htab ⊢
    exact htab
  · rw [if_neg l] at htab ⊢
    exact htab

end
end Uniform2754.Compiler.Tape.ReaderService
