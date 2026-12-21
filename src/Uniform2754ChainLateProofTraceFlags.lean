import Uniform2754ChainLateProofLateExtra
import Uniform2754ChainLateProofTraceMass

/-! A flag records an extra at any reached date in its block. A late
flag forces a terminal peak. Older flags give an upper bound. -/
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
variable {s : Finset (Fin n)}

def flagged (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (l : ℕ) :=
  ∃ i t, l < t ∧ t ≤ l+4 ∧ reached k x (y i) a i t ∧ 1 < rawFactor k x (y i) j t

def mark (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

theorem flag_upper (plan : admissibleStops k x y a r) (peak : peakSet k x y j r s)
    {l u : ℕ} (align : l%4 = 0) (width : u = l+4) :
    (s ∩ period r l u).card ≤ mark (flagged k x y a l) := by
  have small : (s ∩ period r l u).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi q hq
    obtain ⟨si,pi⟩ := mem_inter.mp hi
    obtain ⟨sq,pq⟩ := mem_inter.mp hq
    have h := (mem_filter.mp pi).2
    have g := (mem_filter.mp pq).2
    exact peak.2.1 si sq (by change (r i-1)/4 = (r q-1)/4; omega)
  unfold mark
  split
  · exact small
  next off =>
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,pi⟩ := mem_inter.mp hi
    obtain ⟨lo,top⟩ := (mem_filter.mp pi).2
    exact off ⟨i,r i,lo,by omega,(lastReached (plan.2.2 i)).1,peak.1 i si⟩

theorem flag_lower (plan : admissibleStops k x y a r) (peak : peakSet k x y j r s)
    {l u : ℕ} (align : l%4 = 0) (width : u = l+4) (top : u ≤ j) (late : j ≤ l+8) :
    mark (flagged k x y a l) ≤ (s ∩ period r l u).card := by
  unfold mark
  split
  next on =>
    obtain ⟨i,t,lo,hi,hit,extra⟩ := on
    have e := extraStops plan hit (by omega) (by omega) extra
    rw [←e] at extra
    obtain ⟨q,mem,same,_⟩ := peak.2.2 i extra
    have pos : 0 < r q := by
      by_contra! none
      have g := peak.1 q mem
      rw [rawFactor,if_pos (.inl (by omega))] at g
      exact lt_irrefl _ g
    exact card_pos.mpr ⟨q,mem_inter.mpr ⟨mem,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  next => exact Nat.zero_le _

#print axioms flag_upper
#print axioms flag_lower
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
