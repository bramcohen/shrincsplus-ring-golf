import Uniform2754IncompleteD1LaneStore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

namespace LaneStore

variable {d : LaneStore} {w l m n : ℕ} {f : ℕ → State → ℕ}

def batch (d : LaneStore) (w : ℕ) (f : ℕ → State → ℕ) (l n : ℕ) :=
  (List.range n).all (fun i => d.test w f (l+i))

theorem append (first : d.batch w f l m = true) (rest : d.batch w f (l+m) n = true) :
    d.batch w f l (m+n) = true := by
  simp only [batch,List.all_eq_true,List.mem_range] at *
  intro i hi
  by_cases lt : i < m
  · exact first i lt
  simpa only [show l+m+(i-m) = l+i by omega] using rest (i-m) (by omega)

theorem checked (ok : d.batch w f 0 d.size = true) : d.valid w f := by
  apply ofTest
  simpa only [batch,List.all_eq_true,List.mem_range,zero_add] using ok

end LaneStore

#print axioms LaneStore.append
#print axioms LaneStore.checked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
