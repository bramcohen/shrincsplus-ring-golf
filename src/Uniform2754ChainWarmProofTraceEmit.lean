import Uniform2754ChainWarmProofTraceDispatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

abbrev Emission := Σ _b : Key, Bool × ℕ

def emitted (B : Finset Key) : Finset Emission :=
  B.sigma fun b => (univ : Finset Bool) ×ˢ range (b.live+1)

def issue (e : Emission) := e.1.next e.2.2 (if e.2.1 then 1 else 0)
def lookupEmission (s : Marked) : Emission :=
  ⟨parent s,decide (s.one=1),s.base.lit⟩

theorem refund {B : Finset Key} (ok : ∀ b ∈ B,bucket b=b)
    (e : Emission) (he : e ∈ emitted B) : lookupEmission (issue e) = e := by
  rcases e with ⟨b,z,j⟩
  obtain ⟨hb,hp⟩ := mem_sigma.mp he
  have hj := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)
  obtain ⟨h₁,h₂,h₃⟩ := recover b j (if z then 1 else 0) (ok b hb) hj
  unfold lookupEmission issue
  dsimp only
  rw [h₁,h₂,h₃]
  cases z <;> rfl

def issuedMass (P : Shelf) (unit u p d scale : ℕ) (I : Finset Key) (w R : Key → ℕ)
    (e : Emission) :=
  let b := e.1
  let hits := I.filter (fun x => bucket x = b)
  let data := batch (R b) (b.live+1) hits w (keyPrice P unit u p e.2.1)
  up (limb (R b) data e.2.2) (d*unit) scale

theorem bucketSum (P : Shelf) (unit u p d scale : ℕ) (K : PolicyRow)
    (I B : Finset Key) (w R : Key → ℕ) :
    fromBuckets P unit u p d scale K I B w R =
      (fun f : Row → ℚ => ∑ e ∈ emitted B,
        (issuedMass P unit u p d scale I w R e:ℚ)/scale * f (chooseRow K p (issue e))) := by
  funext f
  unfold fromBuckets emitted
  rw [sum_sigma]
  apply sum_congr rfl
  intro b hb
  have bo : (univ : Finset Bool) = {false,true} := by decide
  rw [sum_product,bo,sum_insert (by decide),sum_singleton]
  rfl

theorem posted (P : Shelf) (unit u p d scale q : ℕ) (K : PolicyRow)
    (I B : Finset Key) (w R : Key → ℕ) (ok : ∀ b ∈ B,bucket b=b)
    (size : ∀ b ∈ B,b.live ≤ q) :
    let M := issuedMass P unit u p d scale I w R
    fromBuckets P unit u p d scale K I B w R =
      rowMass (((emitted B).filter (fun e => K p (issue e) ∧ 0 < M e)).image issue)
        (fun s => M (lookupEmission s)) scale +
      wild q scale (lost K p (emitted B) issue M) := by
  rw [bucketSum]
  refine dispatch _ _ _ _ _ _ _ _ (refund ok) ?_
  intro e he
  obtain ⟨hb,hp⟩ := mem_sigma.mp he
  exact (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)).trans (size _ hb)

#print axioms posted
