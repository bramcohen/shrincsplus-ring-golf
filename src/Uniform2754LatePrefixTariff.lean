import Uniform2754LatePrefixTraceCensus
import Uniform2754LatePrefixMass
import Uniform2754LatePrefixInduction
import Uniform2754LatePrefixAccrue

/-! Plug the rank-averaged fee into the frame induction. Only legal
completions with the specified label require a positive allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
open RankMask Batch Return.OrbitBill

def tariff (k : Fin 3) (p : Profile) : Tariff n j :=
  fun tr x y => (offer k p tr x.1 (fun i => (y i).1)).price

theorem tariff_nn (k : Fin 3) (p : Profile) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    0 ≤ tariff k p tr x y := by
  apply mul_nonneg (offer_nn _ _ _ _ _)
  exact prod_nonneg fun b _ => (piece_bounds _ b).1

private theorem legal_route (w : Ticket) (v : Bucket n) (tr : Trace n j) :
    Legal k (dummy w.1) (dummy ∘ fun i => (v i).1) tr ↔ Legal k w v tr := by
  constructor <;> intro h <;> exact ⟨h.single,h.double,h.idle,h.last⟩

theorem possible_legal {tr : Trace n j} {y : Bucket n}
    (e : possible k tr x.1 (fun i => (y i).1)) : Legal k x y tr := by
  obtain ⟨w,b,v,a,own,s,h,ex,ey,ok,ends,hy,rfl⟩ := e
  have hv : dummy ∘ (fun i => (v i).1) = dummy ∘ (fun i => (y i).1) :=
    funext fun i => congrArg dummy (ey i)
  have good := (legal_route w v _).mpr (replay_legal (y:=v) h s ok ends hy)
  rw [ex,hv] at good
  exact (legal_route x y _).mp good

theorem tariff_pos {p : Profile} {tr : Trace n j} {y : Bucket n}
    (pos : 0 < tariff k p tr x y) :
    Legal k x y tr ∧ (decode k x y tr).label j = p ∧
      tariff k p tr x y = (decode k x y tr).cost * (calendar k x y tr).tests.cost := by
  simp only [tariff,TraceQuote.price,offer] at pos ⊢
  split at pos
  · rename_i h
    rw [if_pos h]
    exact ⟨possible_legal (x:=x) (y:=y) h.1,h.2,rfl⟩
  · simp at pos

theorem of_induction (k : Fin 3) (hn : 0 < n) (hj : j < 44) (p : Profile)
    (proof : Frame.Proof k rankPrice p.recent p.high p.mid (tariff (n:=n) (j:=j) k p)) :
    census k hn hj p ≤ prefixMass k n j p := by
  refine (census_trace k hn hj p).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos _))
  rw [trace_on_tickets]
  exact proof.bound

#print axioms tariff_pos
#print axioms of_induction
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
