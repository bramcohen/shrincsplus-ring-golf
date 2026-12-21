import Uniform2754LateExactPrefixBound
import Uniform2754LateWeightedInitial
import Uniform2754LateWeightedRankCertificate

/-! Keep the initial value exact until all profile charges have been added. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ}

theorem unrounded (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (p : Profile) :
    let r : Row := ⟨Event.width k,n,j⟩
    census k hn hj p ≤ Load.unitCap k * root r (future rankPrice r p.recent p.high p.mid 0) := by
  refine (census_trace k hn hj p).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos _))
  rw [trace_on_tickets]
  let P := certificate (n:=n) k hj lo p
  let q := tariff (n:=n) (j:=j) k p
  let B : Bill n := fun x y => ∑ b, q b x y
  apply box_root k B j
  intro o S
  have start : P.law.valid 0 (rootNode k B o S) :=
    ⟨Frame.first k o S,P.start o S,Frame.first_node q k o S⟩
  simpa only [Node.charge,Node.cap,rootNode,one_mul] using
    P.law.bound (Nat.zero_le _) _ start

theorem Fast.Bound.census_sum {A : Fast.Factors} {u : ℕ}
    (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j)
    (bound : Fast.Bound A ⟨Event.width k,n,j⟩ u)
    (S : Finset Profile) (w : Profile → ℚ) (nn : ∀ i ∈ S, 0 ≤ w i)
    (C : ℚ) (ok : (A.val C).Good)
    (cap : ∀ p ∈ S, p.high + p.mid ≤ p.recent →
      w p * Load.unitCap k ≤ C * A.U.val^p.recent * A.H.val^p.high * A.Z.val^p.mid) :
    ∑ p ∈ S, w p * census k hn hj p ≤ C * ((u:ℚ)/2^256) := by
  refine le_trans ?_ (bound.apply S (fun p => w p * Load.unitCap k)
    Profile.recent Profile.high Profile.mid ?_ C ok cap Rank.rank_certificate hj)
  · apply sum_le_sum
    intro p hp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (unrounded k hn hj lo p) (nn p hp)
  · rintro ⟨a,h,z⟩ _ ⟨b,f,g⟩ _ rfl rfl rfl
    rfl

#print axioms Fast.Bound.census_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
