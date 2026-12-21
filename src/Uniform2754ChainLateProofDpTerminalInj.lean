import Uniform2754ChainLateProofDpSamples
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp

def tickets (d : Sample n j) := (d.1,d.2.1)

theorem paid_off {d : Sample n j} (hd : d ∈ samples k p n j) (t : ℕ) (late : j < t) :
    d.2.2.2 t = ∅ := by
  have m := (mem_samples k p d).mp hd
  obtain ⟨u,a,h⟩ := paid_witness k p m
  rw [←h.2.2.2,eligibility,dif_neg (not_lt.mpr late.le),if_neg late.ne']


theorem terminal_inj (U : Finset (Sample n j)) (paid : ∀ d ∈ U, d ∈ samples k p n j)
    (z : ∀ d ∈ U, ∀ e ∈ U, d.2.2.1 = e.2.2.1)
    (a : ∀ d ∈ U, ∀ e ∈ U, ∀ t ≤ j, d.2.2.2 t = e.2.2.2 t) :
    Set.InjOn (tickets (n:=n) (j:=j)) (↑U) := by
  intro d hd e he eq
  have tr := z d hd e he
  have masks : d.2.2.2 = e.2.2.2 := by
    funext t
    by_cases h : t ≤ j
    · exact a d hd e he t h
    · have hd2 : d ∈ samples k p n j := paid d hd
      have he2 : e ∈ samples k p n j := paid e he
      exact (paid_off (n:=n) (j:=j) k p (d:=d) hd2 t (by omega)).trans
        (paid_off (n:=n) (j:=j) k p (d:=e) he2 t (by omega)).symm
  rcases d with ⟨x,y,w,A⟩
  rcases e with ⟨v,b,r,B⟩
  change w = r at tr
  change A = B at masks
  change (x,y) = (v,b) at eq
  cases eq
  cases tr
  cases masks
  rfl

#print axioms terminal_inj
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
