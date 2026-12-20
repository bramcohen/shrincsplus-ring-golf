import Uniform2754IncompleteWaveEndDraw
import Uniform2754IncompleteWaveBitBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {B : ℕ} {bs : List Bool}

def pathFee (i : Itinerary n) (B : ℕ) :=
  (if B = 28 then i.first.bitFee 28 else 1) * i.last.bitFee 32

theorem pathNN (i : Itinerary n) (B : ℕ) : 0 ≤ i.pathFee B := by
  have nn (l : Leg n) (w : ℕ) : 0 ≤ l.bitFee w :=
    mul_nonneg (mul_nonneg (wordBitsNN ..) (by positivity)) (by positivity)
  exact mul_nonneg (by split; exact nn _ _; exact zero_le_one) (nn _ _)

def extendsEnd (i : Itinerary n) (k : Fin 3) (B : ℕ) (bs : List Bool) (e w : Shape n) :=
  ∃ r b a, i.matched k B r b ∧ i.Closed k r b a ∧ a.e = w ∧
    readBits r B (44-B) = bs ∧ snapshot k B i.own i.late r b = e

def BridgeBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w : Shape n) (A : Finset (Shape n)),
    (∀ e ∈ A, i.extendsEnd k B bs e w) →
    ∑ e ∈ A, bits e i.own ≤ i.pathFee B * bits w i.endSet

theorem terminalImage (stop : B ≤ 32) (z : EndRow i.own) (A : Finset (Shape n))
    (stemmed : ∀ e ∈ A, stem B e = bs) (h : ∀ e ∈ A, i.residual k B e z) :
    ∃ D : Finset (Shape n), (∀ w ∈ D, i.Drawn k (bs.drop (36-B)) z w) ∧
      ∀ e ∈ A, ∃ w ∈ D, i.extendsEnd k B bs e w := by
  have pick (e : A) : ∃ w, i.Drawn k (bs.drop (36-B)) z w ∧ i.extendsEnd k B bs e.val w := by
    obtain ⟨r,b,m,eq,zt,zh⟩ := h e.val e.property
    obtain ⟨a,u⟩ := closed m
    have f := stemmed e.val e.property
    rw [←eq,stemEq stop] at f
    exact ⟨a.e,⟨r,b,a,u,rfl,by rw [←f,dropEq stop],zt,zh⟩,r,b,a,m,u,rfl,f,eq⟩
  choose w hw using pick
  let _ : DecidableEq (Shape n) := Classical.typeDecidableEq _
  refine ⟨A.attach.image w,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact (hw a).1
  exact fun e he => ⟨w ⟨e,he⟩,mem_image_of_mem _ (mem_attach _ _),(hw ⟨e,he⟩).2⟩

theorem residualLe (R : Roots) (small : n ≤ 28) (stop : B ≤ 32)
    (bridge : BridgeBound k n B) {r : Ticket} {b : Bucket n} (m : i.matched k B r b)
    (A : Finset (Shape n)) (stemmed : ∀ e ∈ A, stem B e = bs) (z : EndRow i.own) :
    (∑ e ∈ A, (1/4 : ℚ) * bits e i.own * Masks.ind (i.residual k B e z)) ≤
      i.pathFee B * i.endDraw R (bs.drop (36-B)) z := by
  let P := fun e => i.residual k B e z
  let _ : DecidablePred P := fun _ => Classical.propDecidable _
  let C := A.filter P
  have sub : C ⊆ A := filter_subset P A
  obtain ⟨D,drawn,covers⟩ := terminalImage (k:=k) stop z C (fun e he => stemmed e (sub he))
    (fun _ h => (mem_filter.mp h).2)
  have eq : (∑ e ∈ A, (1/4 : ℚ) * bits e i.own * Masks.ind (i.residual k B e z)) =
      ∑ e ∈ C, bits e i.own / 4 := by
    rw [show C = A.filter P by rfl,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    unfold Masks.ind
    split <;> ring
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endDrawLe R small m D drawn) (pathNN i B))
  rw [mul_sum]
  apply chargeCover C D _ _ (i.extendsEnd k B bs) (fun _ _ =>
    div_nonneg (prod_nonneg fun _ _ => by positivity) (by norm_num)) covers
  intro w _ E _ he
  rw [←sum_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (bridge i bs w E he) (by norm_num)

#print axioms residualLe
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
