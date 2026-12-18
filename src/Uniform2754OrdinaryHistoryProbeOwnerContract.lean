import Uniform2754OrdinaryHistoryProbeOwnerSwap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


open Signed

def bill (d e l m r : ℕ) (cs : List Block) (f : ℕ → ℕ → ℚ) (i : ℕ) :=
  let n := d + (e - r)
  ((i.choose r * e.descFactorial r * n.factorial * m.descFactorial l : ℕ) : ℚ) *
    aggregate cs (fun a k => if a=n then f (i-r) k else 0)

theorem contract (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {w : N → ℚ} {z : N → ℕ} {cs : List Block} (part : Partition w z univ cs)
    (f : ℕ → ℕ → ℚ) :
    (∑ x ∈ rows (univ : Finset D) E F N W r, mix (L.map (booked g (earlyShared x)))
      (fun i => (∏ j ∈ support x,w j) * f i (∑ j ∈ support x,z j)) 0) =
    mix (L.map g) (bill (Fintype.card D) (Fintype.card E) (Fintype.card F)
      (Fintype.card W) r cs f) 0 := by
  have k : booked g ∅ = g := by funext i;simp [booked]
  rw [swapMasks g L h all]
  conv_rhs =>
    arg 1
    rw [←k]
  rw [expandMix g ∅ L h,all,contrib]
  apply sum_congr rfl
  intro U _
  rw [joint U E F W r part (f (U.card-r)),sdiff_empty,zero_add]
  rfl

#print axioms contract
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
