import Uniform2754IncompleteD1ProbeDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below digit)
set_option Elab.async false

def packedProbeOut (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h a w cols x d : ℕ) (v : Move) :=
  ∑ i ∈ range 5, (digit w d (probeDot r t s.center h a v.check w cols x i) : ℚ) *
    probePay r (t+1) f ((target r t s {} v).reset r (t+1)) i

theorem packedProbeLayer {r : Row} {t : ℕ} (op : closing r t = false)
    (cl : closing r (t+1) = true) (f : State → ℚ) (source : State)
    {w b a cols x : ℕ} (ha : a ≤ activeLimit (t%4)) (pad : b+63 ≤ w)
    (src : Below w (2^b) x) (d : ℕ) (hd : d < cols) :
    let s := source.reset r t
    let ms := maskDict (t%4) a
    (∑ l ∈ range ms.length, (digit w (l*cols+d) x : ℚ) *
      step rankPrice r t (step rankPrice r (t+1) f) (masked source (ms.getD l {}))) =
      ∑ h ∈ range (a+1), binomial (s.center-a) (fun j =>
        ((uniformMoves r t s (j+h)).map fun v =>
          (v.weight : ℚ) / 2^v.shift * packedProbeOut r t f s h a w cols x d v).sum) := by
  have hp : t%4 < 3 := by simp [closing] at op; omega
  let ms := maskDict (t%4) a
  let s := source.reset r t
  have eq (h : ℕ) (v : Move) : packedProbeOut r t f s h a w cols x d v =
      probeOut r t f s h ms.length (fun l => ms.getD l {}) (fun l => digit w (l*cols+d) x) v := by
    unfold packedProbeOut probeOut
    apply sum_congr rfl
    intro i _
    rw [probeDotEq r t s.center h a v.check hp ha pad src i d hd]
  refine (probeLayer op cl f source a ms.length (fun l => ms.getD l {})
    (fun l => digit w (l*cols+d) x) (fun _ hi => dictLength (Nat.mod_lt _ (by decide)) ha hi)).trans ?_
  apply sum_congr rfl
  intro h _
  apply congrArg (binomial (s.center-a))
  funext j
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  rw [eq]

#print axioms packedProbeLayer
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
