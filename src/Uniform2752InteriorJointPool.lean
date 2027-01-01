import Uniform2752InteriorBandAssembly

/-! Exact pooled schedule criterion. See JointPool2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1600000
namespace InteriorFold.Bands

def bookKernel : Kernel := fun k q c _ => xOf (bandsAt k q) c

def capacity (k : Fin 3) (q : ℕ) :=
  ∑ c ∈ cases selected k q, kernelCost bookKernel k q c

def Room : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
    prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤ capacity k q

def shareAt (k : Fin 3) (q : ℕ) (c : Case) : ℚ :=
  if capacity k q = 0 then 1 else kernelCost bookKernel k q c / capacity k q

def pooled : Schedule := fun k q c a r =>
  shareAt k q c * Masks.ind (interiorD k q a r ∧ Helpers.A k q a r)

theorem bookCertified : Certified bookKernel :=
  fun _ _ _ _ _ _ => le_rfl

theorem bookPos (k : Fin 3) (q : ℕ) (c : Case) : 0 ≤ kernelCost bookKernel k q c := by
  unfold kernelCost
  positivity

theorem sharePos (k : Fin 3) (q : ℕ) (c : Case) : 0 ≤ shareAt k q c := by
  unfold shareAt
  split
  · norm_num
  · exact div_nonneg (bookPos k q c) (sum_nonneg fun d _ => bookPos k q d)

theorem pooledPos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ pooled k n c a r := by
  intro k n c _ a r
  refine mul_nonneg (sharePos k n c) ?_
  unfold Masks.ind
  split <;> norm_num

theorem sumShares (k : Fin 3) (q : ℕ) :
    1 ≤ ∑ c ∈ cases selected k q, shareAt k q c := by
  by_cases h : capacity k q = 0
  · have hm : (false,q,1) ∈ cases selected k q :=
      mem_cases.mpr ⟨by simp [dates], by simp [caps]⟩
    calc
      1 = shareAt k q (false,q,1) := by simp [shareAt,h]
      _ ≤ _ := single_le_sum (f := shareAt k q) (fun c _ => sharePos k q c) hm
  · simp only [shareAt, if_neg h, ← Finset.sum_div]
    change 1 ≤ capacity k q / capacity k q
    rw [div_self h]

theorem pooledDom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
    interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ c ∈ cases selected k (i.val+1), pooled k (i.val+1) c a r := by
  intro k i _ a r e ok
  simpa only [pooled, Masks.ind, if_pos (And.intro e ok), mul_one] using
    sumShares k (i.val+1)

theorem scaleAvg {A : Type} [Fintype A] (p : ℚ) (f : A → ℚ) :
    avg (fun x => p * f x) = p * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem pooledSound (h : Room) : Sound bookKernel pooled := by
  intro k q lo hi c _
  unfold pooled
  simp_rw [scaleAvg]
  refine (mul_le_mul_of_nonneg_left (h k q lo hi) (sharePos k q c)).trans ?_
  by_cases hz : capacity k q = 0
  · rw [hz, mul_zero]
    exact bookPos k q c
  · rw [shareAt, if_neg hz, div_mul_cancel₀ _ hz]

theorem jointOfRoom (h : Room) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  joint_of_kernel pooledPos pooledDom (pooledSound h) bookCertified

theorem roomNecessary {f : Kernel} {s : Schedule}
    (pos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ s k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases selected k (i.val+1), s k (i.val+1) c a r)
    (sound : Sound f s) (cert : Certified f) : Room := by
  have atIndex (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1) :
      prob (i.val+1) (fun a r => interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r)
        ≤ capacity k (i.val+1) := by
    let q := i.val+1
    have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
        ∑ c ∈ cases selected k q, avg (fun a => avg (s k q c a)) := by
      unfold prob
      rw [← avg_fsum]
      refine avgMono fun a => ?_
      rw [← avg_fsum]
      refine avgMono fun r => ?_
      unfold Masks.ind
      split_ifs with hE
      · exact dom k i lo a r hE.1 hE.2
      · exact sum_nonneg fun c hc => pos k q c hc a r
    exact h.trans (sum_le_sum fun c hc => sound.hX cert k i lo c hc)
  intro k q lo hi
  let i : Fin 28 := ⟨q-1, by omega⟩
  have e : i.val+1 = q := by dsimp [i]; omega
  simpa only [e] using atIndex k i (by omega)

#print axioms bookCertified
#print axioms bookPos
#print axioms sharePos
#print axioms pooledPos
#print axioms sumShares
#print axioms pooledDom
#print axioms scaleAvg
#print axioms pooledSound
#print axioms jointOfRoom
#print axioms roomNecessary
end InteriorFold.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry
