import Uniform2754HighSourceOrderedEventOrdExitRun
import Uniform2754HighSourceOrderedEventTurnsIndep
import Uniform2754HighSourceOrderedEventCompanion44

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

variable (k : Fin 3) {y w : Ticket}

def past44 (y w : Ticket) :=
  y.1.1 = w.1.1 ∧ (routeSplit y.1.2).2 = (routeSplit w.1.2).2 ∧
    (Paths.splitRanks y.2).1 = (Paths.splitRanks w.2).1

theorem low_turn (h : past44 y w) {t : ℕ} (ht : t < 44) :
    Event.turn y t = Event.turn w t := by
  have he := congrArg Fin.val h.2.1
  rw [routeSplit_lo,routeSplit_lo] at he
  have hd : 2^t * 2 ∣ (2:ℕ)^44 := by rw [←pow_succ]; exact pow_dvd_pow _ ht
  have ht' := congrArg (fun a => a % (2^t * 2) / 2^t) he
  simp only [Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self] at ht'
  simp only [Event.turn,ht']

theorem low_site (h : past44 y w) {t : ℕ} (ht : t ≤ 44) :
    (Event.path k y).site t = (Event.path k w).site t := by
  induction t with
  | zero =>
    have ho : Event.owner k y = Event.owner k w := by simp only [Event.owner,h.1]
    simp only [Event.path,ho]
    rfl
  | succ t ih =>
    rw [(Event.path k y).follows,(Event.path k w).follows,ih (by omega)]
    exact congrArg _ (low_turn h ht)

theorem low_resolves (h : past44 y w) (x : Ticket) {t : ℕ} (ht : t < 44) :
    resolves k x y t ↔ resolves k x w t := by
  have hd : (Event.path k y).dir t = (Event.path k w).dir t := low_turn h ht
  simp only [resolves,Sibling,low_site k h ht,low_site k h ht.le,hd,Event.digits,h.2.2]

#print axioms low_resolves
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
