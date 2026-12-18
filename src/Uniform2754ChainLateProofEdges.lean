import Uniform2754ChainLateProofChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def edges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  (univ.filter (fun a : Schedule n j => pathPlan k x y r a ∧ incomingPair a b = u)).image
    (fun a => doubles a b)

theorem edgeLegal {y : Bucket n} {r : Fin n → ℕ} {d : Pattern} (m : d ∈ jointMasks k x y j r) :
    continues (edges k x y j r) 0 false d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  have g := (mem_filter.mp ha).2
  constructor
  · intro i hi
    have z : incomingPair a i = false := by simp [incomingPair,hi]
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g,z⟩,rfl⟩
  · intro i l _ h
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g,pendingIff a i l h⟩,rfl⟩

theorem edgeSupport {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) :
    d ∈ pairedMasks k x y j r b ∧
    (needMask u d).card * 2 ≤ (univ.filter (fun i => 4*b.val < r i)).card := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,e⟩ := mem_filter.mp m
  exact ⟨mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩, e ▸ pairCount g b⟩

theorem twoState (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ edges k x y j r b u, oneSlotCost j q b d *
        V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u) :
    jointPrice k x y j r q ≤ V 0 false := by
  have upper := chainUpper _ _ (slotNN j q) V last step 11 0 rfl false
    (jointMasks k x y j r) (fun _ m => edgeLegal m)
    (fun d _ e _ eq => funext fun i => eq i (Nat.zero_le _))
  unfold jointPrice
  simp_rw [vecPrice]
  simpa only [tailProduct,Nat.zero_le,filter_true] using upper
#print axioms twoState
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
