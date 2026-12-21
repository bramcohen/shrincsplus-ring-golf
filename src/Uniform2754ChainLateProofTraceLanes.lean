import Uniform2754ChainLateProofTraceProjection

/-! Recover the history of center visits up to the stopping date
from a projected helper path and the fixed target path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
namespace StopCover.Projection
variable {n j : ℕ} {I : Type} {k : Fin 3} {p : Profile} {tag : Input n j → I}
    {t : Key n j I} {x y : Ticket} {i : Fin n}

def visits (k : Fin 3) (z : Trace n j) (x : Ticket) (i : Fin n) (y : Ticket) :=
  (∀ d : Fin (j+1), i ∈ (z d).1 ↔ seen z i d.val ∧ together k x y d.val) ∧
  (i ∈ (z (Fin.last j)).1 → together k x y (j+1)) ∧
  (finish z i < j+1 → ¬together k x y (finish z i))

theorem laneVisits (hj : j < 44) (h : laneEvent k p tag t x i y) :
    visits k t.1 x i y := by
  obtain ⟨⟨v,b,z,s⟩,ok,rfl,hx,hy⟩ := h
  change realizes k v b p z s at ok
  change (draw k v).1 = (draw k x).1 at hx
  change (draw k (b i)).1 = (draw k y).1 at hy
  change visits k z x i y
  have same (d : ℕ) (hd : d ≤ j+1) : together k x y d ↔ together k v (b i) d := by
    have le : d ≤ 44 := by omega
    unfold together
    rw [←drawSite k y d le,←drawSite k x d le,←hx,←hy,drawSite,drawSite] <;> exact le
  obtain ⟨a,plan,e⟩ := ok.2.2
  refine ⟨?_,?_,?_⟩
  · intro d
    rw [same d.val (by omega),←e,seen_encode k v b a i d.val (by omega)]
    simp only [encode,retained,mem_filter,mem_univ,true_and]
  · intro h
    rw [←e] at h
    exact (same _ le_rfl).mpr (mem_filter.mp (finalCenter plan h).1).2.2
  · intro lt
    exact fun h => (plan.2.2 i).2.2.2 lt ((same _ lt.le).mp h)

theorem laneVisits_bound (hj : j < 44) :
    probability (laneEvent k p tag t x i) ≤ probability (visits k t.1 x i) :=
  probMono fun _ => laneVisits hj

#print axioms laneVisits_bound
end StopCover.Projection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
