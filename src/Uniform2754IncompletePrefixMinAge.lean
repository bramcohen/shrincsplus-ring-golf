import Uniform2754IncompletePrefixPattern
import Uniform2754IncompletePrefixAttach
import Uniform2754IncompleteSupport
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def minAge (k : Fin 3) (t : ℕ) := min 5 (11-(4+k.val)-t)

theorem actualSample (d : ↥(catalog j k L q)) :
    Stopped.actual k j.val (sample d).2 (sample d).1 d.val.marks := by
  refine ⟨d.val.start,L,d.val.left,d.val.right,?_,rfl⟩
  rw [(fitsSample d).first]
  exact (fitsSample d).split

theorem markAge (d : ↥(catalog j k L q)) (z : Spot) (hz : z ∈ (plan d).pattern.route) :
    minAge k (j.val+1) ≤ z.1 := by
  change z ∈ d.val.marks.map Cover.forget at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have lim := Stopped.actualSupport (actualSample d) a ha
  have eq : Event.width k * 2^(j.val+1+a.i) = 2^(4+k.val+(j.val+1+a.i)) := by
    rw [Event.width,pow_add 2 (4+k.val),pow_add 2 4]
    rfl
  rw [eq] at lim
  change 2^11 ≤ (2:ℕ)^(4+k.val+(j.val+1+a.i)) at lim
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lim
  change minAge k (j.val+1) ≤ a.i
  unfold minAge
  omega

#print axioms markAge
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
