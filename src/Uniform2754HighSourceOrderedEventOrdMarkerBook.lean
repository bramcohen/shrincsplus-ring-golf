import Uniform2754HighSourceOrderedEventOrdMarkerPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (c t : ℕ) (fee : Fin 4 → ℚ)

def targetValue (v : ℕ → ℚ) : Value := fun x n =>
  targetMix (targetKey b) (bookPay k (4*b.val) p c t (safe p x) fee v n)

theorem target_formula (z : Ticket) (x : Res) (v : ℕ → ℚ) (n : ℕ) :
    meanTable k (4*b.val) p (safe p x) fee v n
        (List.replicate c (commonRow z b true) ++ List.replicate t (commonRow z b false)) =
      bookPay k (4*b.val) p c t (safe p x) fee v n (targetKey b (readWord b z)) := by
  have hc := common_book z b true
  have hb := common_book z b false
  rw [win_table k (4*b.val) p _ _ _ _ hc.start hb.start,
    uniform_frequency _ _ _ hc.mass hc.compare,
    uniform_frequency _ _ _ hb.mass hb.compare]
  rfl

theorem target_upper (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) {x y : Res}
    {v w : ℕ → ℚ} (h : x ≤ y) (hn : ∀ i ≤ 16, 0 ≤ v i)
    (hv : ∀ i ≤ 16, v i ≤ w i) (n : ℕ) :
    targetValue k b p c t fee v x n ≤ targetValue k b p c t fee w y n := by
  unfold targetValue
  rw [←avg_targets,←avg_targets]
  apply avgMono
  intro u
  let z := writeWord b default u
  have hz : readWord b z = u := read_write b _ _
  rw [←hz,←target_formula,←target_formula,←mix_table,←mix_table]
  apply mix_increasing
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [(List.mem_replicate.mp hr).2]
      exact uniform_normal z b _
    rw [(List.mem_replicate.mp hr).2]
    exact uniform_normal z b _
  intro xs
  rw [←table_eq,←table_eq]
  exact fold_mono k _ p xs (pay_le_pay p fee hf h hn hv n)

#print axioms target_upper
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
