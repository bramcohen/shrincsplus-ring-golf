import Uniform2754HighSourceOrderedEventOrdPackBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

structure Witness where
  h : ℕ
  p : ℕ
  s : ℕ
  labels : ℕ
  L : ℕ
  book : ℕ
  counts : ℕ

namespace Witness
variable (w : Witness)

structure Valid (b : ℕ) : Prop where
  nonempty : 0 < w.L
  checked : defects b w.h w.p w.s w.labels w.L w.book = 0
  copies : w.counts = census w.labels w.L (_root_.Alias29.FastRows.radix b)

def Applies (k : Fin 3) (b : Fin 11) (phase : Phase) (S : Res) :=
  Profile k b phase (forcedMask phase S) (marked w.s) (rest w.h w.p w.s) (entry w.h)

structure Row (b m n bits scale R word : ℕ) : Prop where
  capacity : compress b m n bits w.counts w.book w.L scale 1 < R
  checked : compress b m n bits w.counts w.book w.L scale R = word

theorem ceiling (k : Fin 3) (b : Fin 11) (phase : Phase) (S : Res) (fee : Fin 4 → ℚ)
    (m n bits scale R word : ℕ) (hv : w.Valid b.val) (ha : w.Applies k b phase S)
    (hr : w.Row b.val m n bits scale R word)
    (hs : 15 ≤ m+n) (hB : poolBase b m n ≤ 2^bits)
    (ht : 0 < scale) (j : ℕ) (hj : j ≤ 16) :
    Marker.free k b phase m n fee S j ≤
      envelope (word / R^j % R) scale (multiplier phase (fun _ => false) fee S) := by
  rw [exact_fraction k b phase S w.h w.p w.s w.labels w.L w.book ha hv.checked
    hv.nonempty m n bits fee hs hB j hj,←denominator_eq,←hr.checked,
    decompress _ _ _ _ _ _ _ _ _ hr.capacity j (by omega),down,hv.copies]
  exact envelope_ge _ _ _ (denominator_pos _ _ _) ht _

#print axioms ceiling
end Witness
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
