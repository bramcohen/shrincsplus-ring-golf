import Uniform2754OrdinaryHistoryProbePickCenterBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
section
section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

abbrev Quad := ↥(Tree.words 4)
def mean2 (f : Quad → Quad → ℚ) :=
  Reentry.avg fun y => Reentry.avg (f y)

def masked (w : Path) (p : X → Path) (y z : Quad) : Job D H := fun u =>
  fullBid d p (futurePath w y z false false) Z (root u) (univ.image u) (score u)

def restored : Job D H :=
  pathJob uniformRank C q (fun k => e (.inr k))
    (fun u => Pool.poolAt p w d Z (root u) (univ.image u) (score u)) (fun _ => 1)

include outside fixedC in
theorem pointMean (x : Named D A.D B.D r b) (i : A.D → Wide.Ticket) (t : B.D → Wide.Ticket) :
    mean2 (fun y z => masked d Z root score w p y z (Assignment.front r b x).1
      (writeAt (Assignment.front r b x).2 i) (writeAt (back r b x) t)) =
    restored d Z e C q root score (Assignment.front r b x).1
      (writeAt (Assignment.front r b x).2 i) (writeAt (back r b x) t) := by
  unfold mean2 masked fullBid restored pathJob
  simp_rw [Pool.aheadPool,Pool.aheadBox,one_mul]
  apply meanSlice e _ C _ q
  intro j
  exact (Pool.centerBox (p:=p) (w:=w) (Z:=Z) (d:=d) x (e (.inl j)) (outside j)
    (root (Assignment.front r b x).1) (score (Assignment.front r b x).1) i t).trans (fixedC j)
end

section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

theorem meanSum {Y : Type} (s : Finset Y) (f : Quad → Quad → Y → ℚ) :
    mean2 (fun y z => ∑ i ∈ s,f y z i) = ∑ i ∈ s,mean2 (fun y z => f y z i) := by
  have swap {A : Type} [Fintype A] (g : A → Y → ℚ) :
      (Reentry.avg fun a => ∑ i ∈ s,g a i) = ∑ i ∈ s,Reentry.avg (fun a => g a i) := by
    unfold Reentry.avg
    rw [sum_comm,sum_div]
  unfold mean2
  simp_rw [swap]

include outside fixedC in
theorem packetMean (A B : Chart) (x : Named D A.D B.D r b) :
    mean2 (fun y z => packet r b A B (masked d Z root score w p y z) x) =
    packet r b A B (restored d Z e C q root score) x := by
  unfold packet
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanSum]
  apply sum_congr rfl
  intro t _
  exact pointMean (A:=A) (B:=B) d Z e C q outside fixedC root score x i t
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

open Wide.History2754.Witness.Discount (Selection)
variable (Q z : ℕ)
    (m : Paired.Mask) (x : Row H 8) (s : Selection)

theorem meanMul (c : ℚ) (f : Quad → Quad → ℚ) :
    mean2 (fun y z => c * f y z) = c * mean2 f := by
  unfold mean2 Reentry.avg
  simp only [←mul_sum,mul_div_assoc]

def meanJob (g : Quad → Quad → Job D H) : Job D H :=
  fun v i t => mean2 (fun y z => g y z v i t)

theorem meanTotal (g : Quad → Quad → Job D H) :
    mean2 (fun y t => menuTotal Q z d r b m x s (g y t)) =
      menuTotal Q z d r b m x s (meanJob g) := by
  unfold menuTotal physicalMenus
  rw [meanSum]
  apply sum_congr rfl
  intro v _
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanMul,meanSum]
  apply congrArg (i.2 * ·)
  apply sum_congr rfl
  intro l _
  exact meanMul _ _

theorem meanPacket (A B : Chart) (g : Quad → Quad → Job D H) (u : Named D A.D B.D r b) :
    packet r b A B (meanJob g) u = mean2 (fun y t => packet r b A B (g y t) u) := by
  unfold packet meanJob
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanSum]
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

open Wide.History2754.Witness.Discount (Selection)
variable (Q z : ℕ)
    (m : Paired.Mask) (x : Row H 8) (s : Selection)


include outside fixedC in
theorem menuMean :
    mean2 (fun y t => menuTotal Q z d r b m x s (masked d Z root score w p y t)) =
      menuTotal Q z d r b m x s (restored d Z e C q root score) := by
  rw [meanTotal (r:=r) (b:=b) d Q z m x s (masked d Z root score w p)]
  unfold menuTotal
  rw [actualMenus _ _ _ _ _ _ _ _ _ _ _ _ (by decide),
      actualMenus _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg (beginQuote _ _ _ _ _ _ _ _)
  funext A
  apply congrArg (quoteFine _ _ _ _ _ _)
  funext B
  apply sum_congr rfl
  intro u _
  rw [meanPacket]
  exact packetMean d Z e C q outside fixedC root score A B u
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
