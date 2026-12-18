import Uniform2754TransportIndependent
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
private theorem ratio {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [DecidableEq (K → V)]
    (D : K → Prop) (s t b : Finset (K → V)) (hb : b.Nonempty)
    (hs : MeasurableOn D s) (ht : MeasurableOn D t)
    (other : MeasurableOn (fun k => ¬D k) b) :
    ((s ∩ b).card : ℚ) / (t ∩ b).card =
    ((s.card : ℚ) / Fintype.card (K → V)) / ((t.card : ℚ) / Fintype.card (K → V)) := by
  have h : (Fintype.card (K → V) : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h' : (b.card : ℚ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hb)).ne'
  rw [div_div_div_cancel_right₀ h,←mul_div_mul_right _ _ h,←Nat.cast_mul,←Nat.cast_mul,
    ←partition_card D s b hs other,←partition_card D t b ht other,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ h']

variable {K A : Type} [Fintype K] [DecidableEq K]
    (w : Layout K) (base : Base) (T : Table) (d : Driver K A)
    {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete base T d z n out choose)
    (again : List K) (fs : List (Visit w))

theorem conditional_count (B : Finset Table) (hb : B.Nonempty)
    (outside : MeasurableOn (fun k => ¬LocalKey k) B)
    {x : K × Coord → Label}
    (hx : x ∈ box (w.build (w.menus base T d g) (w.summary base T d g again fs)).excluded) :
    ((w.historyPart base T d g again fs x ∩ B).card : ℚ) /
      (w.historyEvent base T d g again fs ∩ B).card =
      ∏ j, mass (x j) / norm ((w.build (w.menus base T d g) (w.summary base T d g again fs)).excluded j) := by
  let a := w.menus base T d g
  let u := w.summary base T d g again fs
  unfold historyPart historyEvent
  rw [ratio LocalKey (w.part a u x) (w.event a u) B hb
    (w.part_local a u x) (w.event_local a u) outside]
  exact
    (w.history_law base T d g again fs (x:=x) hx).1

#print axioms conditional_count
end
end Uniform2754.Menu.Transport.QueueSite.Layout
