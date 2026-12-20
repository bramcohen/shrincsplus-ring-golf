import Uniform2754HighSourceOrderedEventOrdSourceBookBlend

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem target_complementary (k : Fin 3) (b : Fin 11) (p : Phase)
    (c t : ℕ) (fee : Fin 4 → ℚ) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (v : ℕ → ℚ) (hv : ∀ i ≤ 16, 0 ≤ v i) :
    Complementary (targetValue k b p c t fee v) := by
  unfold targetValue
  simp_rw [← avg_targets]
  apply blend_avg (fun u x n =>
    bookPay k (4*b.val) p c t (safe p x) fee v n (targetKey b u))
  intro u
  let z := writeWord b default u
  have hz : readWord b z = u := read_write b _ _
  have he : (fun x n => bookPay k (4*b.val) p c t (safe p x) fee v n (targetKey b u)) =
      (fun x n => meanTable k (4*b.val) p (safe p x) fee v n
        (List.replicate c (commonRow z b true) ++ List.replicate t (commonRow z b false))) := by
    funext x n
    rw [target_formula,hz]
  rw [he]
  apply mean_complementary k _ p fee hf v hv
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rw [(List.mem_replicate.mp hr).2]
    exact uniform_normal z b _
  rw [(List.mem_replicate.mp hr).2]
  exact uniform_normal z b _

#print axioms target_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
