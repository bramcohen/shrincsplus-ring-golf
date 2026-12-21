import Uniform2754ChainLateProofDpNode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def exactNode (d : Sample n j) : Node n j :=
  ⟨⟨fun v => v = d.1,fun i v => v = d.2.1 i,d.2.2.1,d.2.2.2⟩,
    ∅,none,initialHistory 0⟩

theorem exact_capacity (V : ℕ → Hist → ℚ) (d : Sample n j) :
    capacity V (j+1) (exactNode d) = atomMass d := by
  have eq (x : Ticket) (y : Bucket n) :
      inside (exactNode d).cell.target (exactNode d).cell.lane x y ↔ x = d.1 ∧ y = d.2.1 :=
    and_congr_right' funext_iff.symm
  simp only [capacity,Nat.not_succ_le_self,if_false]
  rw [←box_average]
  simp_rw [eq]
  simp [avg,atomMass,ite_and,←Finset.sum_div]

theorem last_contract (ok : ℕ → Node n j → Sample n j → Prop)
    (done : ∀ d, ok (j+1) (exactNode d) d) (V : ℕ → Hist → ℚ) (b : Node n j)
    (bound : (∑ d ∈ members k p ok j b, (sampleFee k j d * carryAt k j b d) * atomMass d) ≤ capacity V j b) :
    Contracts k p ok V j b := by
  let U := members k p ok j b
  let f := fun d : Sample n j => (exactNode d,(sampleFee k j d * carryAt k j b d))
  let : DecidableEq (Node n j × ℚ) := Classical.typeDecidableEq _
  refine ⟨U.image f,?_,?_,?_⟩
  · intro c hc
    obtain ⟨d,_,rfl⟩ := mem_image.mp hc
    exact mul_nonneg (sample_nn k _ _) (zero_le_one.trans (carry_one k _ _ _))
  · intro d hd
    refine ⟨f d,mem_image_of_mem _ hd,mem_filter.mpr ⟨(mem_filter.mp hd).1,?_,done d⟩,by rw [carry_end,mul_one]⟩
    exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  · refine le_trans ?_ bound
    have pay := sum_cover (U.image f) U (fun d => {f d})
      (fun c => c.2 * capacity V (j+1) c.1)
      (fun d _ => (sampleFee k j d * carryAt k j b d) * atomMass d)
      (fun d _ _ _ => mul_nonneg (mul_nonneg (sample_nn k _ d) (zero_le_one.trans (carry_one k _ _ _))) (atom_nn d)) (by
        intro c hc
        obtain ⟨d,m,rfl⟩ := mem_image.mp hc
        exact ⟨d,m,mem_singleton_self _,by simp [f,exact_capacity]⟩)
    simpa only [sum_singleton] using pay

#print axioms last_contract
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
