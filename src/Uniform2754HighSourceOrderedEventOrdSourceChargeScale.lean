import Uniform2754HighSourceOrderedEventOrdSourceOffsite
import Uniform2754HighSourceOrderedEventOrdNegativeRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem scale_code (n : ℕ) (hn : n ≤ 48) (w p : ℕ) (hp : w * 2^(48-n) ≤ p) :
    (w:ℚ) / 2^n ≤ (p:ℚ) / 2^48 := by
  have he : (w:ℚ) * 2^(48-n) ≤ (p:ℚ) := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : (0:ℚ) ≤ 2^n))
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel hn]

theorem charge_off {u : Fin 3} {r : Ticket} {H : Ticket → Prop} {t : ℕ} {f : ℚ}
    (hc : Charges u r H t f) (b : Bool) :
    probability (fun s => H s ∧ offEvent u r t b s) ≤
      probability H * (if b then f else 2*f) := by
  cases b
  · exact le_trans (probMono fun _ h => ⟨h.1,h.2.2⟩) hc.1
  exact le_trans (probMono fun _ h => ⟨h.1,h.2.2⟩) hc.2

theorem charge_scale {u : Fin 3} {r : Ticket} {H : Ticket → Prop} {t : ℕ}
    (n : ℕ) (hn : n ≤ 11) (w p : ℕ) (b : Bool)
    (hc : Charges u r H t (w / 2^(n+1)))
    (hp : w * 2^(48-(n+b.toNat)) ≤ p) :
    probability (fun s => H s ∧ offEvent u r t b s) ≤
      probability H * ((p:ℚ)/2^48) := by
  apply (charge_off hc b).trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  apply le_trans _ (scale_code (n+b.toNat) (by cases b <;> simp <;> omega) w p hp)
  cases b
  · simp only [Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,if_false,pow_succ (2:ℚ) n]
    exact le_of_eq (by ring)
  exact le_rfl

#print axioms charge_scale
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
