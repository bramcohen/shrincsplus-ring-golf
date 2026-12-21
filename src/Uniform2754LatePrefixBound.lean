import Uniform2754LatePrefixFirstFrame
import Uniform2754LatePrefixFrameStep

/-! Unconditional prefix certificate for the projected census.
The recurrence does not need an upper bound on the lane count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
theorem initial_coherent (k : Fin 3) (q : Tariff n j) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    Coherent k q 0 (Frame.first k o S) := by
  refine ⟨valid_first k q o S,?_⟩
  intro w v hw hv i
  simp [observed,lastObs_zero]

def certificate (k : Fin 3) (hj : j < 44) (lo : 12 ≤ j) (p : Profile) :
    Frame.Proof k rankPrice p.recent p.high p.mid (tariff (n:=n) (j:=j) k p) where
  valid := Coherent k (tariff k p)
  nn := tariff_nn k p
  start := initial_coherent k (tariff k p)
  done := fun _ h => valid_done lo p h.1
  next := fun _ le _ ok => frame_step (k:=k) (q:=tariff (n:=n) (j:=j) k p)
    (fun _ pos => (tariff_pos pos).1) hj le ok

end Prefix

theorem census_le_prefix_general (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (lo : 12 ≤ j) (p : Profile) : census k hn hj p ≤ prefixMass k n j p :=
  Prefix.of_induction k hn hj p (Prefix.certificate k hj lo p)

theorem census_le_prefix (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (up : n ≤ 28) (lo : 32 ≤ j) (hi : j < 40) (p : Profile) :
    census k hn hj p ≤ prefixMass k n j p :=
  census_le_prefix_general k hn hj (by omega) p

#print axioms census_le_prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
