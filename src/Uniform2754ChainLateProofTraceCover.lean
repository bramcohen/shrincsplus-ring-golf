import Uniform2754ChainLateProofStopCover

/-! Charge a region at each bucket to a trace carrying its final stops.
Once this pointwise comparison has been made, the two averages can be
bounded independently for each trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

variable {n j : ℕ} (k : Fin 3) (hn : 0 < n) (hj : j < 44) (p : Profile)

def fee (x : Ticket) (H : Region n) :=
  let v := representative k hn hj x H
  (leave v (exactSnapshot v).keep).cost

def present (x : Ticket) (b : Bucket n) :=
  (regions k hn hj x).filter fun H => regionLabel k hn hj x H = p ∧ H b

theorem average_sum {A I : Type} [Fintype A] (s : Finset I) (f : I → A → ℚ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm,Finset.sum_div]

theorem open_regions (x : Ticket) :
    (∑ H ∈ (regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p),
      regionWeight k hn hj x H) =
      avg (fun b => ∑ H ∈ present k hn hj p x b, fee k hn hj x H) := by
  let S := (regions k hn hj x).filter fun H => regionLabel k hn hj x H = p
  have eq (b : Bucket n) : present k hn hj p x b = S.filter (fun H => H b) := by
    ext H
    simp only [S,present,mem_filter,and_assoc]
  have one (H : Region n) :
      avg (fun b : Bucket n => if H b then fee k hn hj x H else 0) =
        regionWeight k hn hj x H := by
    change _ = probability H * fee k hn hj x H
    unfold probability avg
    rw [div_mul_eq_mul_div,sum_mul]
    simp only [Masks.ind,ite_mul,one_mul,zero_mul]
  conv_rhs => simp only [eq,sum_filter]
  rw [average_sum S (fun H b => if H b then fee k hn hj x H else 0)]
  exact sum_congr rfl fun H _ => (one H).symm

variable {ι : Type} (traces : Finset ι) (stops : ι → Fin n → ℕ)
    (charge : ι → Ticket → Bucket n → ℚ)

theorem pointwise (x : Ticket) (b : Bucket n)
    (nn : ∀ t ∈ traces, 0 ≤ charge t x b)
    (cover : ∀ H ∈ present k hn hj p x b, ∃ t ∈ traces,
      stops t = (representative k hn hj x H).r ∧ fee k hn hj x H ≤ charge t x b) :
    (∑ H ∈ present k hn hj p x b, fee k hn hj x H) ≤ ∑ t ∈ traces, charge t x b := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  let S := present k hn hj p x b
  let f : S → ι := fun H => (cover H.val H.property).choose
  have ok (H : S) := (cover H.val H.property).choose_spec
  have inj : Function.Injective f := by
    intro H G e
    apply Subtype.ext
    have mh := mem_filter.mp H.property
    have mg := mem_filter.mp G.property
    exact unique k hn hj x mh.1 mg.1 mh.2.2 mg.2.2
      ((ok H).2.1.symm.trans ((congrArg stops e).trans (ok G).2.1))
  have sub : S.attach.image f ⊆ traces := by
    intro t ht
    obtain ⟨H,_,rfl⟩ := mem_image.mp ht
    exact (ok H).1
  calc
    _ = ∑ H ∈ S.attach, fee k hn hj x H.val := (sum_attach S (fee k hn hj x)).symm
    _ ≤ ∑ H ∈ S.attach, charge (f H) x b := sum_le_sum fun H _ => (ok H).2.2
    _ = ∑ t ∈ S.attach.image f, charge t x b := by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun t ht _ => nn t ht

theorem dominated (weight : ι → ℚ)
    (nn : ∀ t ∈ traces, ∀ x b, 0 ≤ charge t x b)
    (cover : ∀ x b, ∀ H ∈ present k hn hj p x b, ∃ t ∈ traces,
      stops t = (representative k hn hj x H).r ∧ fee k hn hj x H ≤ charge t x b)
    (cost : ∀ t ∈ traces, avg (fun x => avg (charge t x)) ≤ weight t) :
    census k hn hj p ≤ Load.unitCap k * ∑ t ∈ traces, weight t := by
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  refine le_trans (b := avg (fun x => avg (fun b => ∑ t ∈ traces, charge t x b))) ?_ ?_
  · apply avgMono
    intro x
    rw [open_regions]
    exact avgMono fun b => pointwise k hn hj p traces stops charge x b
      (fun t ht => nn t ht x b) (cover x b)
  · have e (x : Ticket) := average_sum traces (fun t => charge t x)
    simp_rw [e]
    rw [average_sum traces (fun t x => avg (charge t x))]
    exact sum_le_sum cost

#print axioms dominated
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
