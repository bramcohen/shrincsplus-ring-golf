import Uniform2754IncompleteInventory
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
set_option maxRecDepth 14000
variable {B w : ℕ} {k : Fin 3} {Q : Ticket → Prop} {A : Family n}

def shapePrice (k : Fin 3) (B t : ℕ) (S : Finset (Fin n)) (e : Shape n)
    (W : Finset (Fin n) → ℚ) :=
  (1 / 2^e.1.length : ℚ) * (∏ i∈S,fee t (B+(e.2 i).lag) (e.2 i).bits) *
    (1 + ∑ u∈pairs S, W u) * probability (fun d => selected k B S d e)

def positiveFold (k : Fin 3) (B t : ℕ)
    (W : Finset (Fin n) → Shape n → Finset (Fin n) → ℚ) :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty),
    ∑ e ∈ inventory B S, shapePrice k B t S e (W S e)

/-- The history factor remains the probability of the joint held list.
Only the positive fold and projection are independent of its ticket values. -/
theorem positive (P : _root_.Uniform2754.IncompleteRows.Windows)
    (D : Fin n → Option Spot) (vis : ∀ i, Exposed k t (A i))
    (time : ∀ i,t+stamp D i≤46) (hj : ∀ i, stamp D i≤9) (cut : t≤B)
    (ex : Exposed k w Q) (early : w < B)
    (lo : 4 ≤ n) (hi : n ≤ 28) (stop : B ≤ 44) (align : B = 4*(B/4))
    (target : loose (B/4) Q) (helpers : ∀ i, loose (B/4) (A i))
    (W : Finset (Fin n) → Shape n → Finset (Fin n) → ℚ)
    (wn : ∀ S : Finset (Fin n), S.Nonempty → ∀ e ∈ inventory B S, ∀ u ∈ pairs S, 0 ≤ W S e u)
    (ok : ∀ S : Finset (Fin n), S.Nonempty → ∀ e ∈ inventory B S, ∀ u ∈ pairs S,
      (∏ i∈u,anchorDiscount t (B+(e.2 i).lag)) *
      (∏ i∈u,marker t (B+(e.2 i).lag) (stamp D i))^(u.card-1) ≤ W S e u ^ u.card) :
    probability (fun z : Bucket n × Ticket =>
      Event.regular k z.1 z.2 ∧ Q z.2 ∧ history (held k f t g A D) z.1) ≤
      probability Q * probability (history (held k f t g A D)) *
        Invoice.value (_root_.Uniform2754.IncompleteRows.projection P n B w) *
        positiveFold k B t W := by
  refine (inventoryCover (t:=w) stop Q (held k f t g A D)).trans ?_
  rw [positiveFold,mul_sum]
  refine sum_le_sum fun S hs => ?_
  have ne := (mem_filter.mp hs).2
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  have len : B+e.1.length ≤ 46 := by
    have h := (mem_product.mp he).1
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    rw [←eq,List.length_ofFn]; omega
  have ends (i) (m : i∈S) : B+(e.2 i).lag+(e.2 i).bits.length ≤ 46 := by
    have a := Fintype.mem_piFinset.mp (mem_product.mp he).2 i
    rw [if_pos m] at a
    exact (mem_filter.mp a).2.2.1.le
  have z := projectedMarked (f:=f) (g:=g) P false e.2 ne D vis time (fun i _ => hj i)
    cut ends ex early lo hi stop e.1 len (W S e) (wn S ne e he) (ok S ne e he)
  have h := splitAssignment (t:=w) (k:=k) false S e.2 e.1 align target
    (freeHeld (k:=k) (f:=f) (t:=t) (g:=g) D helpers) (selectedFree k B S e)
  refine le_trans h.le ((mul_le_mul_of_nonneg_right z (probNN _)).trans ?_)
  unfold shapePrice
  exact le_of_eq (by ring)

#print axioms positive
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
