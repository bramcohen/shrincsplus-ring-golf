import Uniform2754OrdinaryHistoryProbePickCenterBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



theorem upTo (a w : Path) (y z : List Bool) (s : ℕ) (hs : s ≤ 32) (r : Run)
    (h : Models a w s r) : Models a (futurePath w y z false false) s r := by
  refine ⟨h.1,?_⟩
  intro t ht
  have lo : s+t < 36 := by omega
  rw [← h.2 t ht]
  have dir : (futurePath w y z false false).dir (s+t)=w.dir (s+t) := by
    simp only [futurePath,if_pos lo]
  simp only [slot,event,through36 _ _ _ _ _ _ lo.le,dir]

theorem matchFuture (a w : Path) (y z : List Bool) (r : Choice)
    (h : Choice.Matches a w 28 r) : Choice.Matches a (futurePath w y z false false) 28 r := by
  refine ⟨upTo a w y z 28 (by decide) r.run h.1,?_⟩
  cases r with
  | plain r => trivial
  | muted i outer bit =>
    obtain ⟨-,m,u,g,p⟩ := h
    have lo : 28+i < 36 := by omega
    have dir (t : ℕ) (ht : t<36) : (futurePath w y z false false).dir t=w.dir t := by
      simp only [futurePath,if_pos ht]
    exact ⟨m,u,by rw [through36 _ _ _ _ _ _ lo.le,dir (28+i-1) (by omega)];exact g,
      by rw [dir _ lo];exact p⟩

end Seam.Pool
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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



theorem contestAvg {Y : Type} [Fintype Y] (l h : Y → Scored H → ℚ) :
    (Reentry.avg fun y => contest Q z d r s (l y) (h y)) =
      contest Q z d r s (fun a => Reentry.avg (fun y => l y a))
        (fun a => Reentry.avg (fun y => h y a)) := by
  unfold contest
  dsimp only
  rw [avgPlus,meanQuote _ _ _ _ l,meanQuote _ _ _ _ h]

theorem contest2 (l h : Quad → Quad → Scored H → ℚ) :
    mean2 (fun y t => contest Q z d r s (l y t) (h y t)) =
      contest Q z d r s (fun a => mean2 (fun y t => l y t a))
        (fun a => mean2 (fun y t => h y t a)) := by
  unfold mean2
  simp_rw [contestAvg]

theorem meanSwitch {Y : Type} [Fintype Y] (f : Quad → Quad → Y → ℚ) :
    mean2 (fun y t => Reentry.avg (f y t)) =
       Reentry.avg (fun x => mean2 (fun y t => f y t x)) := by
  unfold mean2
  have h (y) := Paired.swapAvg (f y)
  simp_rw [h]
  rw [Paired.swapAvg]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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



def nearMenu (a : Scored H) :=
  menuTotal Q z d r b m x s (restored (D:=a.D) d Z e C q (fun _ => none)
    (fun v => a.apply v (fun _ => 0)))

def farMenu (a : Scored H) :=
  menuTotal Q z d r b m x s (restored (D:=Unit ⊕ a.D) d Z e C q
    (fun v => some ((separate v).1 ())) (fun v => a.apply (separate v).2 (fun _ => 0)))

def rowAverage (w : Path) (p : X → Path) :=
  contest Q z d r s
    (fun a => menuTotal Q z d r b m x s (leftJob (fullBid d p w Z) a))
    (fun a => menuTotal Q z d r b m x s (rightJob (fullBid d p w Z) a))

include outside fixedC in
theorem restoredAverage :
    mean2 (fun y t => rowAverage (r:=r) (b:=b) d Z Q z m x s
      (futurePath w y t false false) p) =
      contest Q z d r s (nearMenu (r:=r) (b:=b) d Z e C q Q z m x s)
        (farMenu (r:=r) (b:=b) d Z e C q Q z m x s) := by
  unfold rowAverage
  rw [contest2]
  apply congrArg₂ (contest Q z d r s)
  · funext a
    exact menuMean (D:=a.D) (r:=r) d Z e C q outside fixedC
      (fun _ => none) (fun v => a.apply v (fun _ => 0)) Q z m x s
  funext a
  exact menuMean (D:=Unit ⊕ a.D) (r:=r) d Z e C q outside fixedC
    (fun v => some ((separate v).1 ())) (fun v => a.apply (separate v).2 (fun _ => 0)) Q z m x s

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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



open Wide.History2754.Witness

def amount :=
  Reentry.avg fun x : Row H 8 => contest Q z d r s (nearMenu (r:=r) (b:=b) d Z e C q Q z m x s)
    (farMenu (r:=r) (b:=b) d Z e C q Q z m x s)

include outside fixedC in
theorem physical (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    mean2 (fun y t => ∑ a ∈ R,Wide.History2754.Witness.verifiedSuffix d (futurePath w y t false false) m (p ∘ a)) ≤
      amount (r:=r) (b:=b) d Z e C q Q z m s := by
  let g := fun (y t : Quad) x => rowAverage (r:=r) (b:=b) d Z Q z m x s
    (futurePath w y t false false) p
  trans mean2 (fun y t => Reentry.avg (g y t))
  · apply Reentry.avgMono
    intro y
    apply Reentry.avgMono
    intro t
    exact pricedPopulation Q z d r b m s p (futurePath w y t false false) Z R sub prior hq valid
      (fun a ha j => Pool.matchFuture _ _ _ _ _ (hx a ha j))
      (fun a ha j => Pool.upTo _ _ _ _ _ le_rfl _ (hy a ha j))
  rw [meanSwitch g]
  apply Reentry.avgMono
  intro x
  exact (restoredAverage (r:=r) d Z e C q outside fixedC Q z m x s).le

end Seam.PhysicalSum
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum

structure BatchData (p : X → Path) (w : Path) (r : H → Choice) (b : H → Run) where
  u : ℕ
  key : X → Fin u
  S : H → Finset X
  V : H → Finset X
  Z : H → Finset X
  g : H → Status
  M : H → ℚ
  A : H → ℚ
  N : H → ℚ
  hu : Width u
  hw : (w.site 0).val < u
  old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j)
  sv : ∀ j,V j ⊆ S j
  nv : ∀ j,(V j).Nonempty
  sz : ∀ j,Z j ⊆ V j
  nz : ∀ j,(Z j).Nonempty
  mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j)
  mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j)
  mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j)
  next : ∀ j,Paired.History p key w (Z j) 9 (N j)
    (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j)

namespace BatchData
variable (a : BatchData p w r b)
def v := Wide.plainAfter (afterwards 7 a.g defer r) 8 b (fun _ => true)
abbrev Live := {j : H // (a.v j).live=true}
abbrev Away := {j : H // ¬(a.v j).live=true}

def indexing : a.Live ⊕ Fin (Fintype.card a.Away) ≃ H :=
  (Equiv.sumCongr (Equiv.refl a.Live) (Fintype.equivFin a.Away).symm).trans
    (Equiv.sumCompl (fun j : H => (a.v j).live=true))

def centers (j : a.Live) : Center.Row p w where
  pool := a.Z j.val
  M := a.N j.val
  center x hx := ((a.next j.val).1 x hx).mpr j.property
  cap := by
    have e : a.v j.val=.centered := by
      have h := j.property
      cases eq : a.v j.val <;> simp [eq,Status.live] at h ⊢
    have n : Paired.History p a.key w (a.Z j.val) 9 (a.N j.val) (a.v j.val) := a.next _
    rw [e] at n
    exact n.2

theorem noDark (j : a.Live) : a.indexing (.inl j) ∉ eligibleLate b := by
  intro h
  exact Bool.noConfusion (j.property.symm.trans (darkAway a.mz a.nz a.next j.val h))

def labels (k : Fin (Fintype.card a.Away)) := a.indexing (.inr k)

theorem noncenter (k) : (a.v (a.labels k)).live=false :=
  Bool.eq_false_iff.mpr ((Fintype.equivFin a.Away).symm k).property

theorem exhaustive (j : H) (hj : (a.v j).live=false) : ∃ k,a.labels k=j := by
  obtain ⟨i,rfl⟩ := a.indexing.surjective j
  cases i with
  | inl j => exact Bool.noConfusion (j.property.symm.trans hj)
  | inr k => exact ⟨k,rfl⟩

end BatchData
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))

def batchRow (k : Fin (Fintype.card a.Away)) : BidRow PairBid p w q0 :=
  let u := (Assignment.front r b y).1
  BidRow.localRow early late y q0 a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    (a.labels (order k)) (a.noncenter (order k)) 1 zero_le_one

theorem realized :
    packet r b early late (restored d a.Z a.indexing a.centers q0 root score) y ≤
      PhysicalSum.direct uniformRank a.centers (a.batchRow d q0 root score early late y order) := by
  let u := (Assignment.front r b y).1
  exact localRealization early late y q0
    (fun v => poolAt p w d a.Z (root v) (univ.image v) (score v))
    a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    uniformRank (fun _ => by unfold uniformRank;positivity) a.centers a.labels order
    a.noncenter a.exhaustive (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1) (by simp)

end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
