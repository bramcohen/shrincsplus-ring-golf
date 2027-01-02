import Uniform2752LargeFirstReadPowers
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Tariff
variable (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket) (c : Change) (x : p.History k t c)

def idleWord (f : Option (Fin 4)) : ℕ := if f.isSome then 1 else 16

theorem idle_factor (f : Option (Fin 4)) (g : Fin (must f) → ℕ) :
    (if f.isSome then ∏ i, g i else 16) = (∏ i, g i) * idleWord f := by
  cases f
  · haveI : IsEmpty (Fin (must none)) := inferInstanceAs (IsEmpty (Fin 0))
    simp [idleWord]
  simp [idleWord]

theorem block_volume (z : Fin 11) :
    p.blockPower k t r c x z =
    (∏ i : Fin (t.state z.castSucc).1.val, p.volume k t r c x (.inl ⟨z,i⟩)) *
    ((∏ i : Fin ((t.arrivals z).val - must (compulsory c z)),
        p.volume k t r c x (.inr (.inl ⟨z,i⟩))) *
      ((∏ i : Fin (must (compulsory c z)), p.volume k t r c x (.inr (.inr ⟨z,i⟩))) *
        idleWord (compulsory c z))) := by
  simp only [blockPower,Rank.bitsFactor,entry_volume,extra_volume,fixed_volume,idle_factor]

theorem power_volume :
    p.totalPower k t r c x =
      (∏ a, (p.volume k t r c x a : ℚ)) * ∏ z, (idleWord (compulsory c z) : ℚ) := by
  unfold totalPower
  simp only [block_volume,Nat.cast_mul,Nat.cast_prod,prod_mul_distrib,Runs,Entries,Extras,Fixed,
    Fintype.prod_sum_type,Fintype.prod_sigma,mul_assoc]

end Tariff
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Tariff
variable (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket) (c : Change) (x : p.History k t c)

variable (q j h : ℕ) (M : Fin 11 → Miss) (front : ℚ)

/-- The unused filler cancels exactly. Keep the spare factor even for
a formal history specifying zero arrivals alongside a forced one. -/
def netPrice (z : Fin 11) (m : Miss) : ℚ :=
  let s := (p.rates k).slots p.initial j z
  let f := compulsory c z
  (if f.isSome then 16^(Rank.spare f (t.arrivals z).val) else 1) *
    Rank.orderedPrice s.law f (t.state z.castSucc) (t.arrivals z) *
    s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) m

theorem net_eq (z : Fin 11) (m : Miss) :
    p.readPrice k j t c z m = p.netPrice k t c j z m * idleWord (compulsory c z) := by
  unfold readPrice netPrice idleWord
  dsimp only
  cases compulsory c z with
  | none =>
    have spare (n : ℕ) : Rank.spare none n = 1 := by
      unfold Rank.spare
      change n - 0 + 1 - n = 1
      omega
    simp only [spare,Option.isSome_none,Bool.false_eq_true,if_false,Nat.cast_ofNat]
    ring
  | some a => simp

theorem owner_eq :
    p.shiftFactor k q t h =
      Retained.Prefix.share (Event.width k) q (t.state 0).1.val *
        ((p.terminalRate t : ℚ) / 2048)^h := by
  unfold shiftFactor Retained.Prefix.share
  ring

theorem net_total :
    front * ((∏ z, p.readPrice k j t c z (M z)) * p.shiftFactor k q t h) /
      p.totalPower k t r c x =
    Retained.Prefix.share (Event.width k) q (t.state 0).1.val *
      (front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ a, (1 / (p.volume k t r c x a : ℚ))) := by
  have pos : (0 : ℚ) < ∏ z, (idleWord (compulsory c z) : ℚ) := by
    apply prod_pos
    intro z _
    unfold idleWord
    split <;> norm_num
  simp only [net_eq,prod_mul_distrib,power_volume,owner_eq,prod_div_distrib,prod_const_one]
  rw [show front * (((∏ z, p.netPrice k t c j z (M z)) *
      ∏ z, (idleWord (compulsory c z) : ℚ)) *
      (Retained.Prefix.share (Event.width k) q (t.state 0).1.val *
        ((p.terminalRate t : ℚ) / 2048)^h)) =
      (Retained.Prefix.share (Event.width k) q (t.state 0).1.val *
        (front * ((p.terminalRate t : ℚ) / 2048)^h * ∏ z, p.netPrice k t c j z (M z))) *
        ∏ z, (idleWord (compulsory c z) : ℚ) by ring,
      mul_div_mul_right _ _ pos.ne']
  ring

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
