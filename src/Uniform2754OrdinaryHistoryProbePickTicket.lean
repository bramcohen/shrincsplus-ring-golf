import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryProbePickCertified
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

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)


open Signed Reentry.Uniform2754.HighSource.Rolling
def item {D : Type} [Fintype D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (early late : Chart) :=
  ∑ y : Named D early.D late.D r b,(∏ i,(a.centers i).M) *
    mix (wholeList (a.batchRow d q0 root score early late y (Equiv.refl _)))
      (rateTable (Fintype.card a.Live)) 0

def nearItems : Board H := fun _ (t : Scored H) =>
  a.item (D:=t.D) d q0 (fun _ => none) (fun v => t.apply v (fun _ => 0))

def farItems : Board H := fun _ (t : Scored H) =>
  a.item (D:=Unit ⊕ t.D) d q0 (fun v => some ((separate v).1 ()))
    (fun v => t.apply (separate v).2 (fun _ => 0))

theorem itemized :
    a.PricedMenus d q0 m (a.nearItems d q0) (a.farItems d q0) := by
  constructor <;> intro x t A B _
  · exact Accepted.itemized (fun _ => Equiv.refl _) le_rfl
  exact Accepted.itemized (fun _ => Equiv.refl _) le_rfl

theorem unconditional (size : Fintype.card H ≤ 78)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d)
    (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s (a.nearItems d q0) (a.farItems d q0) :=
  a.certified d q0 Q z m s size (a.itemized d q0 m) prior hq valid R sub

end BatchData
end Seam.Pool
end

namespace Seam.PhysicalSum
open Pool

def quadIso : Quad ≃ Bits 4 where
  toFun y i := y.val[i.val]?.getD false
  invFun v := ⟨[v 0,v 1,v 2,v 3],(Tree.memWords _ _).mpr rfl⟩
  left_inv y := Subtype.ext (firstFour _ y.property)
  right_inv v := by funext i;fin_cases i <;> rfl

theorem redrawPath (k : Fin 3) (c : Core k) (y z : Quad) :
    routeOf k (redraw k 10 (redraw k 9 c (quadIso y)) (quadIso z)) =
      futurePath (routeOf k c) y z false false := by
  let t := redraw k 10 (redraw k 9 c (quadIso y)) (quadIso z)
  have h : (routeOf k t).dir = (futurePath (routeOf k c) y z false false).dir := by
    funext i
    by_cases lo : i<36
    · have u := redrawPast k 10 (redraw k 9 c (quadIso y)) (quadIso z) i (by change i<40;omega)
      rw [show (routeOf k t).dir i = _ from u,redrawPast k 9 c (quadIso y) i lo]
      simp only [futurePath,if_pos lo]
    by_cases hi : i<44
    · by_cases mid : i<40
      · have a : i/4=(10:Fin 11).val → False := by change i/4=10 → False;omega
        have b : i/4=(9:Fin 11).val := by change i/4=9;omega
        have f : i%4=i-36 := by omega
        simp only [t,routeOf,redraw,dif_pos hi,if_neg a,if_pos b,futurePath,
          if_neg lo,if_pos mid,quadIso,Equiv.coe_fn_mk,f]
      have b : i/4=(10:Fin 11).val := by change i/4=10;omega
      have f : i%4=i-40 := by omega
      simp only [t,routeOf,redraw,dif_pos hi,if_pos b,futurePath,
        if_neg lo,if_neg mid,if_pos hi,quadIso,Equiv.coe_fn_mk,f]
    simp only [routeOf,dif_neg hi,futurePath,if_neg lo,if_neg (by omega : ¬ i<40),
      if_neg hi,ite_self]
  exact congrArg (fun d : ℕ → Bool =>
    (⟨Nat.rec (motive:=fun _ => Site) ((routeOf k c).site 0) (fun j x => step x (d j)),d,
      fun _ => rfl⟩ : Path)) h

theorem refreshTail (k : Fin 3) (F : Path → ℚ) :
    (Reentry.avg fun c : Core k => F (routeOf k c)) =
    (Reentry.avg fun c : Core k => mean2 (fun y z => F (futurePath (routeOf k c) y z false false))) := by
  rw [refresh k 10,refresh k 9]
  apply congrArg Reentry.avg
  funext c
  unfold mean2
  rw [avgCongr quadIso.symm]
  apply congrArg Reentry.avg
  funext y
  rw [avgCongr quadIso.symm]
  apply congrArg Reentry.avg
  funext z
  exact congrArg F (redrawPath k c y z)

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

variable (w : Path) (j : ℕ) (hj : j ≤ 7)
    (f : Paired.Mask) (a : H → Path) (y z : Quad)

theorem aheadDir (t : ℕ) (h : t<36) :
    (futurePath w y z false false).dir t = w.dir t := by simp only [futurePath,if_pos h]

include hj in
theorem aheadDuty :
    Duties (futurePath w y z false false) (4*j) f a ↔ Duties w (4*j) f a := by
  unfold Duties
  apply forall_congr'
  intro i
  rw [through36 _ _ _ _ _ _ (by omega : 4*j+i.val ≤ 36),aheadDir _ _ _ _ (by omega : 4*j+i.val-1<36)]

include hj in
theorem aheadDigit (u : H → Fin (radix j)) (v : Fin (radix j)) :
    digitMask a (futurePath w y z false false) j f u v ↔ digitMask a w j f u v := by
  unfold digitMask
  apply forall_congr'
  intro i
  have e : Sibling (futurePath w y z false false) (4*j+i.val) = Sibling w (4*j+i.val) := by
    rw [Sibling,through36 _ _ _ _ _ _ (by omega : 4*j+i.val ≤ 36),aheadDir _ _ _ _ (by omega)]
    rfl
  simp only [Contacts.Direct,GoodSend,e]

include hj in
theorem aheadWord (d : Paired.Mask) (g : Quad → Quad → (H → Path) → ℚ) :
    mean2 (fun y z => avg (realWord (futurePath w y z false false) j f d (g y z) a)) =
      avg (realWord w j f d (fun x => mean2 (fun y z => g y z x)) a) := by
  rw [meanSwitch (fun y z => realWord (futurePath w y z false false) j f d (g y z) a)]
  apply congrArg Reentry.avg
  funext u
  by_cases ok : Duties w (4*j) f a
  · simp only [realWord,aheadDuty _ _ hj,aheadDigit _ _ hj,if_pos ok]
    exact meanMul _ _
  letI : Nonempty Quad := ⟨quadIso.symm (fun _ => false)⟩
  simp only [realWord,aheadDuty _ _ hj,if_neg ok,mean2,avgConst]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

def averaged (w : Path) (d : Fin 4) (f : Paired.Mask) (a : H → Path) :=
  mean2 (fun y z => Wide.History2754.Witness.verifiedSuffix d (futurePath w y z false false) f a)
def averagedFee (w : Path) (d : Fin 4) : Cut.Fee H :=
  fun i a => ∑ m ∈ Partial.missing d,avg
    (realWord w 7 (Partial.due i d m) m (averaged w d m) a)

theorem throughMask (w : Path) (d : Fin 4) (i : Bool) (a : H → Path) :
    mean2 (fun y z => Wide.History2754.Witness.maskedFee d (futurePath w y z false false) i a) =
      averagedFee w d i a := by
  unfold Wide.History2754.Witness.maskedFee averagedFee
  rw [meanSum]
  apply sum_congr rfl
  intro m _
  exact aheadWord w 7 le_rfl (Partial.due i d m) a m (fun y z =>
    Wide.History2754.Witness.verifiedSuffix d (futurePath w y z false false) m)

theorem throughPrice (w : Path) (d : Fin 4) (n : ℕ) (i : Bool) (a : H → Path) :
    mean2 (fun y z => Cut.priceTo (futurePath w y z false false) 7
      (Wide.History2754.Witness.maskedFee d (futurePath w y z false false)) n i a) =
      Cut.priceTo w 7 (averagedFee w d) n i a := by
  induction n generalizing i a with
  | zero => exact throughMask w d i a
  | succ n ih =>
    simp only [Cut.priceTo]
    rw [meanSum]
    apply sum_congr rfl
    intro m _
    rw [aheadWord w _ (Nat.sub_le _ _) _ a m
      (fun y z => Cut.priceTo (futurePath w y z false false) 7
        (Wide.History2754.Witness.maskedFee d (futurePath w y z false false)) n (pending m))]
    simp only [ih]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

theorem averagedNN (w : Path) (d : Fin 4) (m : Paired.Mask) (a : H → Path) :
    0 ≤ averaged w d m a := by
  unfold averaged mean2 Reentry.avg
  refine div_nonneg (sum_nonneg fun y _ => div_nonneg (sum_nonneg fun z _ => ?_)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact Wide.History2754.Witness.verifiedNN ..

theorem averagedTicket (k : Fin 3) (n : ℕ) (d : Fin 4) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
    avg (fun z : Core k => avg (fun a : Fin n → Core k =>
      Cut.priceTo (routeOf k z) 7 (averagedFee (routeOf k z) d) 7 false (routeOf k ∘ a))) := by
  let F (w : Path) := avg (fun a : Fin n → Core k => Cut.priceTo w 7
    (Wide.History2754.Witness.maskedFee d w) 7 false (routeOf k ∘ a))
  have h : occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k * avg (fun z : Core k => F (routeOf k z)) :=
    Cut.ticketBound k n 7 (28+d.val) (by omega) (by omega) (deepAt (28+d.val)) (fun _ _ h=>h)
      _ _ (fun z => Wide.History2754.Witness.maskedResidual d (routeOf k z))
      (Wide.History2754.Witness.maskedPoint k d)
  rw [refreshTail k F] at h
  refine h.trans_eq ?_
  apply congrArg (Load.unitCap k * ·)
  apply congrArg Reentry.avg
  funext z
  unfold F
  rw [meanSwitch]
  apply congrArg Reentry.avg
  funext a
  exact throughPrice ..

end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
