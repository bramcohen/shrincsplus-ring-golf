import Uniform2754HighSourceOrderedEventOrdPackAverage
import Uniform2754HighSourceOrderedEventOrdPackBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def key (P : PairData) : Quad := (P.x,P.y,P.u,P.v)

abbrev Classes {α : Type} [Fintype α] (K : α → Quad) := ↥(univ.image K)

def multiplicity {α : Type} [Fintype α] (K : α → Quad) (t : Classes K) :=
  (univ.filter (fun i => K i = t.val)).card

theorem group_count {α : Type} [Fintype α] (K : α → Quad) (f : Quad → ℕ) :
    (∑ t : Classes K, multiplicity K t * f t.val) = ∑ i, f (K i) := by
  unfold multiplicity
  refine (Finset.sum_attach (univ.image K) (fun t => (univ.filter (fun i => K i = t)).card * f t)).trans ?_
  rw [←sum_fiberwise_of_maps_to (fun i => mem_image_of_mem K (s:=univ) (a:=i))]
  apply sum_congr rfl
  intro t _
  rw [←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def merged {α : Type} [Fintype α] (K : α → Quad) (m n B : ℕ) :=
  combined m n (fun t : Classes K => t.val.1) (fun t => t.val.2.1)
    (fun t => t.val.2.2.1) (fun t => t.val.2.2.2) (multiplicity K) B

theorem merged_eq {α : Type} [Fintype α] (K : α → Quad) (m n B : ℕ) :
    merged K m n B = ∑ i,
      ((K i).1 + (K i).2.1 * B)^m * ((K i).2.2.1 + (K i).2.2.2 * B)^n :=
  group_count K (fun t => (t.1+t.2.1*B)^m * (t.2.2.1+t.2.2.2*B)^n)

#print axioms merged_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
