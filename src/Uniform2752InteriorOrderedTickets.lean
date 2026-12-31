import Uniform2752InteriorProposal
import Uniform2752InteriorOrderedPool

/-! Exact source payments before prefix pooling. See InteriorOrderedTickets2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
variable {k : Fin 3} {q : ℕ} {S : Source k q}

structure OrderedBill (S : Source k q) (s : Finset Case) (n : ℕ) where
  sz : ℕ → ℕ
  depth : ℕ
  d : ℕ
  hd : 0 < d
  M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ
  R : ∀ b, Fin (sz b) → Fin (sz b) → Prop
  Y : Case → ∀ b, Fin (sz b) → ℚ
  A : Case → ∀ b, Fin (sz b) → ℕ
  V : ∀ b, Fin (sz b) → ℕ
  init : List ℕ
  read : ℕ → Fin (sz 0)
  physical : ∀ c ∈ s, ∃ h : ExactSource S c, h.p.initial = init ∧
    ∀ i < init.length, (qat h.p.outputVec i).2 ≤ Y c 0 (read i)
  ord : ∀ c ∈ s, ∀ b ≤ depth, ∀ i j, R b i j → A c b i ≤ A c b j
  shift : ∀ b < depth, ShiftRows (R b) (R (b+1)) (M b)
  top : ∀ c ∈ s, ∀ i, Y c depth i ≤ A c depth i
  step : ∀ c ∈ s, ∀ b < depth, ∀ v, OrderedVec (R (b+1)) v →
    (∀ j, Y c (b+1) j ≤ v j) → ∀ i, (d : ℚ) * Y c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * v j
  last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i
  row : ∀ b < depth, ∀ i,
    d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i
  cap : ∑ i ∈ range init.length, init.getD i 0 * V 0 (read i) ≤ n

theorem OrderedBill.paid {s : Finset Case} {n : ℕ} (p : OrderedBill S s n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q) := by
  refine le_trans (b := ∑ c ∈ s, handoff * ((∑ i ∈ range p.init.length,
    (p.init.getD i 0 : ℚ) * p.Y c 0 (p.read i)) / denom k q)) ?_ ?_
  · refine sum_le_sum fun c hc => ?_
    rw [← S.family.toPaths.average selected c]
    obtain ⟨h,eq,up⟩ := p.physical c hc
    unfold denom
    refine h.bound.trans ?_
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (by positivity)) (by norm_num [handoff])
    rw [Inputs.exactValue, rat_sum, eq]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (up i (mem_range.mp hi)) (Nat.cast_nonneg _)
  have cap := (Nat.cast_le (α := ℚ)).mpr p.cap
  simp only [Nat.cast_sum, Nat.cast_mul] at cap
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_trans ?_ cap) (by unfold denom; positivity))
    (by norm_num [handoff])
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (ordered_pool s p.sz p.depth p.d p.hd p.M p.R p.Y p.A p.V p.ord p.shift p.top
      p.step p.last p.row (p.read i)) (Nat.cast_nonneg _)

theorem ordered_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (_lo : 4 ≤ i.val+1),
      ∃ S : Source k (i.val+1),
        let q := i.val+1
        let C := cases selected k q
        let key := bandKey k q
        ∀ g ∈ C.image key,
          Nonempty (OrderedBill S (C.filter (fun c => key c = g))
            (grant (C.image key) (quota k q) (proposedShares k q) g))) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  apply proposal_tickets
  intro k i lo
  obtain ⟨T,h⟩ := data k i lo
  refine ⟨T,fun g hg => ?_⟩
  obtain ⟨bill⟩ := h g hg
  exact bill.paid

#print axioms OrderedBill.paid
#print axioms ordered_tickets
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
