import Uniform2754ChainLateProofDpSampleCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

structure Cell (n j : ℕ) where
  target : Ticket → Prop
  lane : Fin n → Ticket → Prop
  trace : Trace n j
  mask : ℕ → Finset (Fin n)

def withinCell (t : ℕ) (b : Cell n j) (d : Sample n j) :=
  inside b.target b.lane d.1 d.2.1 ∧
    (∀ u : Fin (j+1), u.val < t → d.2.2.1 u = b.trace u) ∧
      ∀ u < t, d.2.2.2 u = b.mask u

theorem leaf_bound (U : Finset (Sample n j)) (b : Cell n j)
    (paid : ∀ d ∈ U, d ∈ samples k p n j)
    (sub : ∀ d ∈ U, withinCell (j+1) b d) :
    (∑ d ∈ U, atomMass d) ≤ boxMass b.target b.lane := by
  refine terminal_box U (terminal_inj k p U paid ?_ ?_) _ _ (fun d hd => (sub d hd).1)
  · intro d hd e he
    funext u
    exact ((sub d hd).2.1 u u.isLt).trans ((sub e he).2.1 u u.isLt).symm
  · intro d hd e he t ht
    exact ((sub d hd).2.2 t (Nat.lt_succ_of_le ht)).trans
      ((sub e he).2.2 t (Nat.lt_succ_of_le ht)).symm

#print axioms leaf_bound
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
