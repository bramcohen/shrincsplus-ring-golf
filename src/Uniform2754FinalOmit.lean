import Uniform2754FinalEvent
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
variable (a : SetData) (t : Carry)
variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (visit a)
include hg in
theorem batch_nn (n : ℕ) (c : Place → ℕ) (H : Body c) : 0 ≤ (B) g n c H := by
  induction n generalizing c with
  | zero => exact hg _ _
  | succ n ih =>
    rw [batch,visit,Law.ev]
    exact sum_nonneg fun j _ => mul_nonneg ((law a).pos _) (umean_nonneg (fun x => ih _ _))



theorem conditioned (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (visit a) g n (fun _ => 0) default =
    roll (law a) (fun u => umean (Body u) (g u)) n (fun _ => 0) := by
  have eq (f : Place → Ticket → ℚ) :
      visit a f = 1*(law a).ev (fun j => umean Ticket (f j)) := (one_mul _).symm
  simpa only [one_pow,one_mul] using batchStart _ _ _ eq g n
variable (u : Input)
def game : Game Answer := ⟨pass a u.t,dist a u.t,u.oth,event,event_mono,u.other⟩


theorem marginal_mean (j : Place) (n : ℕ) :
    batch (visit a) (marginal j) n (fun _ => 0) default =
      Distinct.single ((law a).wt j) (full (Census.tier j)) n 0 := by
  rw [conditioned]
  have d (c : Place → ℕ) : umean (Body c) (marginal j c) = full (Census.tier j) (c j) :=
    FitsCert.one (fun i => Bucket (c i)) j (share (Census.tier j))
  simp only [d]
  exact Distinct.first (law a) j (full (Census.tier j)) n (fun _ => 0)



end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
