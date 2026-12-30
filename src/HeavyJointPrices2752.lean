import HeavyJoint2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
variable {n : ℕ} {k : Fin 3} {p : Fin 44} {x : Ticket}

def price40 (p : Fin 44) (n d : ℕ) (z : Key) :=
  z.2.coeff n d * ∑ g ∈ templates (span p.val) d,
    applyLanes id (Fourth.ending p g) (group40 p.val n z.2.recent z.1) 0 0

def price44 (p : Fin 44) (n d : ℕ) (z : Key) :=
  z.2.coeff n d * ∑ g ∈ templates (span p.val) d,
    sizeFactor g.length * applyLanes id (Close.ending p g) (group44 p.val n z.2.recent z.1) 0 0

theorem history40 (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (hi : p.val < 40)
    (m : Fin 9) :
    avg (Fourth.aggregate40 k p m hn) ≤
      ∑ z ∈ cells n, mass k hn p.isLt z * price40 p n (m.val+3) z := by
  unfold Fourth.aggregate40
  refine collect k hn p.isLt _ (price40 p n (m.val+3)) ?_
  intro x H mem
  let v := representative k hn p.isLt x H
  have rep : Reentry.Uniform2754.HighSource.history v.H = H := (represents k hn p.isLt x mem).1
  obtain ⟨b,hb,gen⟩ := builtFrom k hn p.isLt x mem
  have hit : Reentry.Uniform2754.HighSource.history v.H b := by rw [rep]; exact hb
  have h := basket_price40 gen hit (exactSnapshot v) lo hi m
  unfold laneBill40 at h
  simp_rw [group40_eq] at h
  refine (mul_le_mul_of_nonneg_left h (probNN (Reentry.Uniform2754.HighSource.history v.H))).trans_eq ?_
  rw [rep]
  unfold regionWeight key regionLabel price40
  dsimp only [v]
  simp only [mul_assoc]

theorem history44 (k : Fin 3) (hn : 0 < n) (lo : 40 ≤ p.val) :
    avg (Close.aggregate44 k p hn) ≤
      ∑ z ∈ cells n, mass k hn p.isLt z * ∑ d ∈ Icc 3 n, price44 p n d z := by
  unfold Close.aggregate44
  refine collect k hn p.isLt _ (fun z => ∑ d ∈ Icc 3 n, price44 p n d z) ?_
  intro x H mem
  let v := representative k hn p.isLt x H
  have rep : Reentry.Uniform2754.HighSource.history v.H = H := (represents k hn p.isLt x mem).1
  obtain ⟨b,hb,gen⟩ := builtFrom k hn p.isLt x mem
  have hit : Reentry.Uniform2754.HighSource.history v.H b := by rw [rep]; exact hb
  change probability (Reentry.Uniform2754.HighSource.history v.H) * Close.allBaskets p v ≤ _
  rw [Close.allBaskets,mul_sum,mul_sum]
  refine sum_le_sum fun d _ => ?_
  have h := basket_price44 gen hit (exactSnapshot v) lo d
  unfold laneBill44 at h
  simp_rw [group44_eq] at h
  refine (mul_le_mul_of_nonneg_left h (probNN (Reentry.Uniform2754.HighSource.history v.H))).trans_eq ?_
  rw [rep]
  unfold regionWeight key regionLabel price44
  dsimp only [v]
  simp only [mul_assoc]

#print axioms history40
#print axioms history44
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
