import Uniform2754ChainLateProofMenu
import Uniform2754ChainLateProofTraceStops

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

theorem average_sum {A I : Type} [Fintype A] (s : Finset I) (f : I → A → ℚ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm,Finset.sum_div]

variable {ι : Type} (traces : Finset ι) (stops : ι → Fin n → ℕ)
    (charge : ι → Ticket → Bucket n → ℚ)

theorem pointwise (x : Ticket) (b : Bucket n)
    (nn : ∀ t ∈ traces, 0 ≤ charge t x b)
    (cover : ∀ H ∈ overlaps k hn hj x p b, ∃ t ∈ traces,
      stops t = (representative k hn hj x H).r ∧ premiumFor k hn hj x H ≤ charge t x b) :
    (∑ H ∈ overlaps k hn hj x p b, premiumFor k hn hj x H) ≤ ∑ t ∈ traces, charge t x b := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  let S := overlaps k hn hj x p b
  let f : S → ι := fun H => (cover H.val H.property).choose
  have ok (H : S) := (cover H.val H.property).choose_spec
  have inj : Function.Injective f := by
    intro H G e
    apply Subtype.ext
    have mh := mem_filter.mp H.property
    have mg := mem_filter.mp G.property
    exact sameEnds k hn hj x (mem_filter.mp mh.1).1 (mem_filter.mp mg.1).1 mh.2 mg.2
      ((ok H).2.1.symm.trans ((congrArg stops e).trans (ok G).2.1))
  have sub : S.attach.image f ⊆ traces := by
    intro t ht
    obtain ⟨H,_,rfl⟩ := mem_image.mp ht
    exact (ok H).1
  calc
    _ = ∑ H ∈ S.attach, premiumFor k hn hj x H.val := (sum_attach S (premiumFor k hn hj x)).symm
    _ ≤ ∑ H ∈ S.attach, charge (f H) x b := sum_le_sum fun H _ => (ok H).2.2
    _ = ∑ t ∈ S.attach.image f, charge t x b := by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun t ht _ => nn t ht

theorem dominated (weight : ι → ℚ)
    (nn : ∀ t ∈ traces, ∀ x b, 0 ≤ charge t x b)
    (cover : ∀ x b, ∀ H ∈ overlaps k hn hj x p b, ∃ t ∈ traces,
      stops t = (representative k hn hj x H).r ∧ premiumFor k hn hj x H ≤ charge t x b)
    (cost : ∀ t ∈ traces, avg (fun x => avg (charge t x)) ≤ weight t) :
    census k hn hj p ≤ Load.unitCap k * ∑ t ∈ traces, weight t := by
  rw [reprice]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  refine le_trans (b := avg (fun x => avg (fun b => ∑ t ∈ traces, charge t x b))) ?_ ?_
  · apply avgMono
    intro x
    exact avgMono fun b => pointwise k hn hj p traces stops charge x b
      (fun t ht => nn t ht x b) (cover x b)
  · have e (x : Ticket) := average_sum traces (fun t => charge t x)
    simp_rw [e]
    rw [average_sum traces (fun t x => avg (charge t x))]
    exact sum_le_sum cost

theorem bySchedule (seen : ι → Fin n → ℕ → Prop) (weight : ι → ℚ)
    (nn : ∀ t ∈ traces, ∀ x b, 0 ≤ charge t x b)
    (cover : ∀ x b (a : Schedule n j) r s, admissibleStops k x b a r →
      peakSet k x b j r s → runProfile j r s = p →
      ∃ t ∈ traces, (∀ i u, u ≤ j+1 → (seen t i u ↔ reached k x (b i) a i u)) ∧
        affordable k x b j r (charge t x b))
    (cost : ∀ t ∈ traces, avg (fun x => avg (charge t x)) ≤ weight t) :
    census k hn hj p ≤ Load.unitCap k * ∑ t ∈ traces, weight t := by
  refine dominated k hn hj p traces (fun t i => lastDate j (seen t i)) charge weight nn ?_ cost
  intro x b H m
  obtain ⟨m',hb⟩ := mem_filter.mp m
  obtain ⟨mem,label⟩ := mem_filter.mp m'
  obtain ⟨_,_,g⟩ := builtFrom k hn hj x mem
  have hit : history (representative k hn hj x H).H b := by
    rw [(represents k hn hj x mem).1]
    exact hb
  have plan := assignedPlan k hn hj x mem hb
  obtain ⟨t,ht,eq,paid⟩ := cover x b _ _ _ plan (isPeak g hit) ((labelByPeriod g).symm.trans label)
  refine ⟨t,ht,?_,discount k hn hj x mem hb _ paid⟩
  funext i
  have e : (range (j+2)).filter (seen t i) =
      (range (j+2)).filter (reached k x (b i) (planFor k hn hj x H) i) := by
    apply filter_congr
    exact fun u hu => eq i u (Nat.le_of_lt_succ (mem_range.mp hu))
  exact (congrArg (fun S : Finset ℕ => S.sup id) e).trans (lastDate_eq (plan.2.2 i))

#print axioms bySchedule
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
