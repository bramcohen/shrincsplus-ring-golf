import Uniform2754ChainLateProofTraceMass

/-! Compare the averaged book with a refinement of its histories.
Refined traces may carry additional observations and charge any one
eligible extra per block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {p : Profile}

theorem peak_le (hn : 0 < n) {r : Fin n → ℕ} {s : Finset (Fin n)}
    (peak : peakSet k x b j r s) {cost : ℚ} (paid : affordable k x b j r cost) :
    netCharge k x b j r s ≤ cost := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let fee := fun i => rawFactor k x (b i) j (r i)
  have pos (i : Fin n) : 0 < fee i := by
    unfold fee rawFactor
    split_ifs <;> norm_num
  obtain ⟨u,extra,distinct,le⟩ := paid
  have sel (i) (hi : i ∈ u) := peak.2.2 i (extra i hi)
  choose! f hf h using sel
  have inj : Set.InjOn f (↑u) := by
    intro i hi a ha e
    apply distinct hi ha
    change (r i-1)/4 = (r a-1)/4
    rw [←(h i hi).1,←(h a ha).1,e]
  have sub : u.image f ⊆ s := image_subset_iff.mpr hf
  have bigger := prod_le_prod_of_subset_of_one_le (f:=fee) sub
    (fun i _ => (pos i).le) (fun i hi _ => (peak.1 i hi).le)
  rw [prod_image inj] at bigger
  have lower : (∏ i ∈ u, fee i) ≤ ∏ i ∈ s, fee i :=
    (prod_le_prod (fun i _ => (pos i).le) (fun i hi => (h i hi).2)).trans bigger
  exact (div_le_div_of_nonneg_left (prod_nonneg fun i _ => (pos i).le)
    (prod_pos fun i _ => pos i) lower).trans le

theorem book_sum (k : Fin 3) (hn : 0 < n) (hj : j < 44) (hp : p ∈ grid n) :
    mass (book k hn hj) p = Load.unitCap k * ∑ z : Trace n j, traceWeight k p z := by
  unfold mass
  apply congrArg (Load.unitCap k * ·)
  refine sum_bij (fun t _ => t.1) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro t ht u hu eq
    have h : t.2.val = p := (mem_filter.mp ht).2
    have g : u.2.val = p := (mem_filter.mp hu).2
    exact Prod.ext eq (Subtype.ext (h.trans g.symm))
  · intro z _
    exact ⟨(z,⟨p,hp⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro t ht
    have h : t.2.val = p := (mem_filter.mp ht).2
    exact congrArg (fun q => traceWeight k q t.1) h

theorem refineMass {I : Type} (k : Fin 3) (hn : 0 < n) (hj : j < 44) (hp : p ∈ grid n)
    (S : Finset I) (project : I → Trace n j) (price : I → Ticket → Bucket n → ℚ)
    (weight : I → ℚ) (nn : ∀ t ∈ S, ∀ x b, 0 ≤ price t x b)
    (cover : ∀ x b z s, realizes k x b p z s →
      ∃ t ∈ S, project t = z ∧ affordable k x b j (finish z) (price t x b))
    (budget : ∀ t ∈ S, avg (fun x => avg (price t x)) ≤ weight t) :
    mass (book k hn hj) p ≤ Load.unitCap k * ∑ t ∈ S, weight t := by
  rw [book_sum k hn hj hp]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  have maps : ∀ t ∈ S, project t ∈ (univ : Finset (Trace n j)) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to maps weight]
  apply sum_le_sum
  intro z _
  let U := S.filter fun t => project t = z
  have nnU (x : Ticket) (b : Bucket n) (t : I) (ht : t ∈ U) :=
    nn t (mem_filter.mp ht).1 x b
  refine le_trans (b := avg (fun x => avg (fun b => ∑ t ∈ U, price t x b))) ?_ ?_
  · apply avgMono
    intro x
    apply avgMono
    intro b
    unfold terminalCharge
    split
    next h =>
      obtain ⟨t,ht,e,paid⟩ := cover x b z h.choose h.choose_spec
      exact (peak_le hn h.choose_spec.1 paid).trans
        (single_le_sum (nnU x b) (mem_filter.mpr ⟨ht,e⟩))
    next => exact sum_nonneg (nnU x b)
  · have e (x : Ticket) := average_sum U (fun t => price t x)
    simp_rw [e]
    rw [average_sum U (fun t x => avg (price t x))]
    exact sum_le_sum fun t ht => budget t (mem_filter.mp ht).1

#print axioms refineMass
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
