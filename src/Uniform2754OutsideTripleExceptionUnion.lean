import Uniform2754OutsideTripleExceptionOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}

/-- Each bill may use a different label, a different repair cap and a
different continuation majorant. Only the positive cover is required. -/
theorem offerCover {ι : Type} (s : Finset ι) (idx : ι → Fin n)
    (W : ι → Bucket n → ℚ) (Q c : ι → ℚ)
    (nn : ∀ z ∈ s, ∀ a, 0 ≤ W z a)
    (rate : ∀ z ∈ s, ExceptRates k t r (W z) (idx z) (Q z))
    (cap : ∀ z ∈ s, NearCap k t r (idx z) (Q z) (c z))
    (hq : ∀ z ∈ s,Q z ≤ 30) (hc : ∀ z ∈ s,1144/1000000 ≤ c z)
    (ht : t < 44) (hn : n ≤ 28)
    (U : Bucket n → ℚ) (A : Bucket n → Prop)
    (part : ∀ a, A a → repair t k n a r)
    (cover : ∀ a, A a → U a ≤ ∑ z ∈ s, if Used (Event.tapes k a)
      (Event.path k r) (t+1) (idx z) then W z a else 0) :
    mass U A ≤ ∑ z ∈ s,c z * mass (W z)
      (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) (idx z)) := by
  refine le_trans ?_ (sum_le_sum (s:=s) (fun z h =>
    offerPrice (nn z h) (rate z h) (cap z h) (hq z h) (hc z h) ht hn))
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    simp only [part a h,true_and]
    exact cover a h
  apply sum_nonneg
  intro z hz
  split
  · exact nn z hz a
  exact le_rfl

theorem offerUnion (s : Finset (Fin n)) {W : Bucket n → ℚ} {Q c : ℚ}
    (nn : ∀ a, 0 ≤ W a) (rate : ∀ i ∈ s, ExceptRates k t r W i Q)
    (cap : ∀ i ∈ s, NearCap k t r i Q c) (hq : Q ≤ 30) (hc : 1144/1000000 ≤ c)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ ∃ i ∈ s,
      Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      c * ∑ i ∈ s, mass W (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
  rw [mul_sum]
  refine offerCover s id (fun _ => W) (fun _ => Q) (fun _ => c)
    (fun _ _ => nn) rate cap (fun _ _ => hq) (fun _ _ => hc) ht hn W _ (fun _ h => h.1) ?_
  intro a h
  obtain ⟨i,hi,hit⟩ := h.2
  refine le_trans ?_ (single_le_sum (f:=fun j => if Used (Event.tapes k a)
    (Event.path k r) (t+1) j then W a else 0) (fun _ _ => ite_nonneg (nn a) le_rfl) hi)
  exact (if_pos hit).symm.le

#print axioms offerCover
#print axioms offerUnion
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
