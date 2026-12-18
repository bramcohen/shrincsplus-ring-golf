import Uniform2754ChainLateProofRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def admitsKey (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (key r : Fin n → ℕ) :=
  ∃ a : Schedule n j, admissibleStops k x y a r ∧ runKey k x y a = key

theorem uniqueStops {y : Bucket n} {key r s : Fin n → ℕ}
    (h : admitsKey k x y j key r) (g : admitsKey k x y j key s) : r = s := by
  obtain ⟨a,⟨_,_,ha⟩,e⟩ := h
  obtain ⟨b,⟨_,_,hb⟩,f⟩ := g
  funext i
  obtain ⟨l,u,c,d⟩ := ha i
  obtain ⟨l',u',c',d'⟩ := hb i
  exact runStart_injective u u' d d'
    ((runStart_eq l c).symm.trans ((congrFun (e.trans f.symm) i).trans (runStart_eq l' c')))

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)

theorem coverRun (p : Profile) (y : Bucket n) (T : Finset (Fin n → ℕ))
    (price : (Fin n → ℕ) → ℚ) (nn : ∀ a ∈ T, 0 ≤ price a)
    (contains : ∀ a ∈ routeSet k hn hj x p y, runKey k x y a ∈ T)
    (upper : ∀ key ∈ T, ∀ r, admitsKey k x y j key r →
      affordable k x y j r (price key)) :
    tally k hn hj p x y ≤ ∑ key ∈ T, price key := by
  let S := overlaps k hn hj x p y
  let f := fun H : Region n => runKey k x y (planFor k hn hj x H)
  have mem {H} (e : H ∈ S) : H ∈ regions k hn hj x ∧ H y :=
    ⟨(mem_filter.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩
  have inj : Set.InjOn f (↑S) := by
    intro H h G g eq
    exact sameRun k hn hj x (mem h).1 (mem g).1 (mem h).2 (mem g).2 eq
  have has {H} (m : H ∈ S) : f H ∈ T := contains _ (mem_image_of_mem _ m)
  have sub : S.image f ⊆ T := by
    intro v hv
    obtain ⟨H,m,rfl⟩ := mem_image.mp hv
    exact has m
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => nn a ha))
  rw [sum_image inj]
  apply sum_le_sum
  intro H m
  obtain ⟨hh,hit⟩ := mem m
  exact discount k hn hj x hh hit _ (upper _ (has m) _
    ⟨_,assignedPlan k hn hj x hh hit,rfl⟩)
#print axioms coverRun
#print axioms uniqueStops
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
