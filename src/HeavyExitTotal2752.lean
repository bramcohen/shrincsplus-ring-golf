import HeavyExitNear2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open Donor Uniform2752InteriorBandRates

def immediateAt (a : Bucket q) (u : Term q) (m s dst : ℕ) (cost : Fin q → ℚ) :=
  Enumerated u.1 ∧ nearTag u.1 = m+1 ∧
    ∀ i, cost i ≠ 0 → Named u m i ∧ a i ∉ arrival k r (j+1+m) ∧
      cost i = (Leg.mk (j+1+m+1) s ((Event.path k (a i)).site (j+1+m+1)).val dst).delta

theorem near_sum (a : Bucket q) (u : Term q) (hj : j < 36) {m : ℕ}
    (zero : zeroPrefix k r j hj (m+1))
    (pass : passes (firstFrame k r j) (Event.tapes k a) (j+1) u)
    (s dst : ℕ) (triple z : Bool) (age : m ≤ if triple then 1 else 5)
    (dest : if z then distant (Event.path k r) s dst else normalTarget (Event.path k r) s dst)
    (cost : Fin q → ℚ) (h : immediateAt k r j a u m s dst cost) :
    ∑ i, cost i ≤ nearCap triple z (s-j) / 2048 := by
  obtain ⟨e,tag,actual⟩ := h
  obtain ⟨i,hi,unique⟩ := name u e tag
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).mpr
    by_cases nz : cost i = 0
    · rw [nz,zero_mul]
      exact cap_nn _ _ _
    obtain ⟨_,out,eq⟩ := actual i nz
    rw [eq]
    exact named_cost k r j u a hj zero i hi pass out s dst triple z age dest
  intro l _ ne
  by_contra nz
  exact ne (unique l (actual l nz).1)

theorem exit_total (a : Bucket q) (I : Uniform2752InteriorBandRates.Inputs)
    (width : I.u = 16 ↔ k = 0) (bound : peak k a r (survivors k a r) ≤ I.e)
    (s dst : ℕ) (z : Bool) (hs : s ≤ 45) (guard : z = true → s = 44)
    (dest : if z then distant (Event.path k r) s dst else normalTarget (Event.path k r) s dst)
    (central near : Fin q → ℚ) (actual : ∀ l, central l ≠ 0 → ∃ t : ℕ,
      (Event.path k (a l)).site t = (Event.path k r).site t ∧
      (Event.path k (a l)).site (t+1) ≠ (Event.path k r).site (t+1) ∧
      central l = (Leg.mk (t+1) s ((Event.path k (a l)).site (t+1)).val dst).delta)
    (small : ∑ i, near i ≤ nearCap I.triple z (s-I.j) / 2048) :
    (∑ i, (central i + near i)) ≤
      ((extra I s z : ℚ) + nearCap I.triple z (s-I.j)) / 2048 := by
  rw [sum_add_distrib,add_div]
  exact add_le_add (central_budget k r a I width bound s dst z hs guard dest central actual) small
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.near_sum
#print axioms MarkerTerms.NearArc.exit_total
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
