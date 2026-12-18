import Uniform2754HighSourceLast
import Uniform2754HighSourceExposure
import Uniform2754HighSourcePartition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n r : ℕ} {k : Fin 3} {H G : Ticket → Prop}

def leafFactor (n r : ℕ) : ℚ := min 1 (2*n/2^(min 11 (46-r)))

theorem leaf (b : Bucket n) (h : Exposed k r H) (u : r≤46)
    (covers : ∀ x, G x → H x ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) :
    probability G ≤ probability H * leafFactor n r := by
  have base := probNN H
  unfold leafFactor
  rw [mul_min_of_nonneg _ _ base,mul_one]
  refine le_min (probMono (fun x hx => (covers x hx).1)) ?_
  let dst (i : Fin n × Bool) := step ((Event.path k (b i.1)).site 45) i.2
  let C := probability H * (1 / 2^(min 11 (46-r)))
  have a : probability G ≤ ∑ _i : Fin n × Bool, C := by
    apply bucketUnion G univ (fun i x => H x ∧ (Event.path k x).site 46 = dst i)
    · intro x hx
      obtain ⟨h0,g⟩ := covers x hx
      obtain ⟨i,v⟩ := lastPairOfGuard k x b g (Event.terminal k x).v
      have e : (Event.path k x).site 46 = step (Event.terminal k x).mid (Event.terminal k x).v := by
        rw [(Event.path k x).follows 45,(Event.path k x).follows 44]
        rfl
      rcases v with v|v
      · exact ⟨(i,false),mem_univ _,h0,e.trans v⟩
      exact ⟨(i,true),mem_univ _,h0,e.trans v⟩
    exact fun i _ => pointAfter h u le_rfl (dst i)
  refine a.trans_eq ?_
  simp [C]
  ring
#print axioms leaf
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
