import Uniform2754HeaderPAllowance
import Uniform2754DrawPPrice
import Uniform2754DrawPLaw
import Uniform2754DrawPKernel
import Uniform2754HeaderReplay
import Alias29ExternalTicket
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def header (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) (n : ℕ) (H : Bucket n) :=
  ratio P * External.header k n H

theorem headerOK (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) (n : ℕ) :
    umean (Bucket n) (header P k n) ≤ extra P k n := by
  unfold header External.header External.amount extra
  rw [umean_mul_left,umean_mul_left,cap_scale P,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Event.detached k n) (Load.capPos k)) (ratio_pos P).le

def readHeader (P : _root_.Alias29.U2754.DigestP.Point) (m : Mask (Fin 512)) (j : Place)
    (c : Place → ℕ) (H : Body c) :=
  if j ∈ m.allowed then header P (Census.tier j) (c j) (H j) else 0

theorem header_at (P : _root_.Alias29.U2754.DigestP.Point) (m : Mask (Fin 512)) (t : _root_.Alias29.U2754.DigestP.Carry P)
    (j : Place) (n : ℕ) :
    batch (conditionalDraw P m t) (readHeader P m j) n (fun _ => 0) default ≤
      Distinct.single (Reweighted.rate m.weight (Census.tier j))
        (if j ∈ m.allowed then extra P (Census.tier j) else fun _ => 0) n 0 := by
  let g := if j ∈ m.allowed then extra P (Census.tier j) else fun _ => 0
  rw [same_draw P m t (fun _ _ _ _ _ => 0),Load.conditioned]
  have bound (c : Place → ℕ) : umean (Body c) (readHeader P m j c) ≤ g (c j) := by
    by_cases e : j ∈ m.allowed
    · unfold readHeader g; simp only [if_pos e]
      exact (FitsCert.one (fun i => Bucket (c i)) j (header P (Census.tier j) (c j))).le.trans (headerOK P _ _)
    · unfold readHeader g; simp only [if_neg e]
      exact (umean_const _ _).le
  refine (Load.rollMono m.law bound _ _).trans_eq ?_
  refine (Distinct.first m.law j g n (fun _ => 0)).trans ?_
  refine Load.replaceRate _ _ _ _ ?_
  by_cases e : j ∈ m.allowed
  · exact Or.inl (m.exactRate j e)
  · exact Or.inr (if_neg e)
#print axioms header_at
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
