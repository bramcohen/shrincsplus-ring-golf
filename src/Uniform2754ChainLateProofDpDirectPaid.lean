import Uniform2754ChainLateProofDpDirectColumns
import Uniform2754ChainLateProofDpDirectDegree
namespace Uniform2754.DirectKernel
open Finset Alias29.FastRows Alias29.PairLite

/-- The bank needs only degrees that fit within the current load.
If an excess degree has nonzero weight the check fails. -/
def paid (b s n k d : ℕ) (r g : Packet) (weight : ℕ → ℕ) :=
  if acc weight (d+1) == 0 then some 0
  else if k+d ≤ n then
    combine s (d+1) weight (applyPacket b s (d+1) ((k+d+1)*6) r g)
  else none

theorem paid_eq {b s n k d : ℕ} {r g : Packet} {f : Matrix} {v weight : ℕ → ℕ}
    (left : k+d ≤ n → r.rates s (d+1) ((k+d+1)*6) f)
    (right : k+d ≤ n → g.covers b ((k+d+1)*6) v)
    (room : k+d ≤ n → sumRows (d+1) ((k+d+1)*6) f * ((k+d+1)*6 * 2^b) < 2^s)
    {t : ℕ} (ok : paid b s n k d r g weight = some t) :
    (∑ e ∈ range (d+1), weight e * ∑ j ∈ range ((k+d+1)*6), f e j * v j) = t := by
  unfold paid at ok
  split at ok
  · rename_i hz
    exact combine_eq (s := s) (v := none) (fun _ _ _ h => nomatch h)
      (by simp only [combine, hz, if_true]; exact ok)
  split at ok
  · rename_i hk
    exact combine_eq (fun e he _ hz =>
      applyPacket_eq (by omega) (left hk) (right hk) (room hk) hz e he) ok
  contradiction

#print axioms paid_eq
end Uniform2754.DirectKernel
