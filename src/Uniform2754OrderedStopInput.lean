import Uniform2754ChainOrderedProofSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Batch Paths Finset Reentry.Partial Reentry.Partial.Flex Reentry.Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace Stopping
variable {g d : ℕ} {a w : Path} {X I : Type} [Fintype I] [DecidableEq I]

def trace (g d : ℕ) (a w : Path) :=
  ∀ n < len g d, (Reentry.slot a w 36 n).live = true ↔ n < d

def exit (g : ℕ) : Run → ℕ
  | .initial q => min g q
  | _ => g

theorem hit_exit {q : ℕ} (hg : g ≤ 8) (hd : d ≤ g)
    (h : trace g d a w) (r : Models8 a w (.initial q)) : min g q = d := by
  have z (n : ℕ) (hn : n < len g d) : n < q ↔ n < d := by
    have e := h n hn
    rw [r.2 n (by unfold len at hn;omega),Run.atSlot] at e
    split_ifs at e <;> simp_all [Event.live]
    omega
  rcases lt_trichotomy (min g q) d with l|l|l
  · have := z q (by unfold len;omega)
    omega
  · exact l
  have := z d (by unfold len;omega)
  omega

variable {P : X → Path} {U : Finset X}

theorem early_input (hg : g ≤ 8) (hd : d < g)
    (on : ∀ x ∈ U, (P x).site 36 = w.site 36)
    (stop : ∀ x ∈ U, trace g d (P x) w) :
    Input P w U .centered (fun _ => (U.card:ℚ) * 2^(len g d)) := by
  have total : (U.card:ℚ) ≤ (U.card:ℚ) * 2^(len g d) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  refine ⟨Or.inr rfl,fun _ => (Nat.cast_nonneg _).trans total,
    fun a ha => iff_of_true (on a ha) rfl,?_,?_,?_⟩
  · intro r hr c
    have ne : r.toll ≠ 1 := by
      intro z
      rw [farStart z] at c
      contradiction
    cases r with
    | initial q =>
      rcases (Reentry.Partial.pool P w U (.initial q)).eq_empty_or_nonempty with h|⟨x,hx⟩
      · rw [h,card_empty,Nat.cast_zero]
        unfold bits8
        positivity
      obtain ⟨h,r⟩ := mem_filter.mp hx
      have e := hit_exit hg hd.le (stop x h) r
      have eq : (Run.initial q).finalBit8 - (Run.initial q).first8 = len g d := by
        simp only [Run.finalBit8,Run.first8,len];omega
      rw [bits8,eq,←mul_assoc,mul_comm _ (U.card:ℚ),mul_assoc,one_div,
        inv_mul_cancel₀ (by positivity),mul_one]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    | dark => contradiction
    | _ => exact (ne rfl).elim
  · intro y _
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans total
  intro e _
  rw [Reentry.Partial.bandBox]
  apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  rw [card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right total (by norm_num)

#print axioms early_input
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full

theorem carry_trace (k : Fin 3) (x y : Ticket) (h : pattern 35 d (len g d) x) :
    trace g d (carry k x 35 g y) (Event.path k x) := by
  have bit (n : ℕ) (hn : n < g) : (carry k x 35 g y).dir (36+n) = !(Event.turn x 35) := by
    have e : (carry k x 35 g y).dir (36+n) = (firstFrame k x 35).turnBit false := by
      simp [carry,walk,travel,show ¬36+n<35 by omega,show 36+n≠35 by omega,
        show 36+n<35+1+g by omega]
    rw [e]
    change (if !(Event.turn x 35) then !false else false) = _
    cases Event.turn x 35 <;> decide
  have site (n : ℕ) (hn : n ≤ d) (ng : n ≤ g) :
      (carry k x 35 g y).site (36+n) = (Event.path k x).site (36+n) := by
    induction n with
    | zero => exact at36 _
    | succ n ih =>
      rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega) (by omega),bit n (by omega)]
      have e : Event.turn x (36+n) ≠ Event.turn x 35 :=
        fun eq => (show n≠d by omega) ((h n (by unfold len;omega)).mp eq)
      have eq : (!(Event.turn x 35)) = Event.turn x (36+n) := by
        cases a : Event.turn x 35 <;> cases b : Event.turn x (36+n) <;> simp [a,b] at e ⊢
      rw [eq]
      rfl
  intro n hn
  have e := h n hn
  unfold len at hn
  have nd : n ≤ d := by omega
  unfold Reentry.slot Reentry.event
  simp only [emit,site n nd (by omega),if_true,bit n (by omega)]
  change (if (!(Event.turn x 35)) = Event.turn x (36+n) then
    Reentry.Event.follow else Reentry.Event.depart).live = true ↔ n < d
  change Event.turn x (36+n) = Event.turn x 35 ↔ n=d at e
  cases a : Event.turn x 35 <;> cases b : Event.turn x (36+n) <;>
    simp [a,b,Reentry.Event.live] at e ⊢ <;> omega

#print axioms carry_trace
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
