import Uniform2754HighSourceOrderedEventOrdResetLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem hazard {a t : ℕ} (hr : Exposed k a H) (hu : a ≤ t) (ht : t < 46)
    (K : Ticket → Prop) (sub : ∀ y, K y → H y) (hoff : ∀ y, K y → ¬onS k x y t) :
    probability (fun y => K y ∧ resolves k x y t) ≤ probability H * rateAfter (t-a) ∧
    probability (fun y => K y ∧ onS k x y (t+1)) ≤ probability H * rateAfter (t-a) * (1/2) := by
  let test := fun (S : Finset Site) (y : Ticket) => H y ∧ (Event.path k y).site t ∈ S
  have hh : ∀ S : Finset Site, S.card ≤ 1 →
      probability (test S) ≤ probability H * rateAfter (t-a) := by
    intro S hs
    apply (aliasAfter hr hu ht.le S).trans
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    apply mul_le_of_le_one_left _ (by exact_mod_cast hs)
    unfold rateAfter
    positivity
  constructor
  · apply le_trans _ (hh _ (resolving_card k x t))
    exact probMono fun y hy => ⟨sub y hy.1,
      mem_erase.mpr ⟨hoff y hy.1,resolves_site_mem k x y t hy.2⟩⟩
  have he : Exposed k t (test (arriving k x t)) := by
    apply (hr.later hu).both
    intro i hi n y b hy
    rw [Wide.start k y i b hi ht.le]
    exact hy
  apply le_trans _ ((turnExact he ht (!(Event.turn x t))).le.trans _)
  · exact probMono fun y hy => ⟨⟨sub y hy.1,mem_erase.mpr
      ⟨hoff y hy.1,arrive_site_mem k x y t hy.2⟩⟩,arrival_bit k x y t (hoff y hy.1) hy.2⟩
  exact mul_le_mul_of_nonneg_right (hh _ (arriving_card k x t)) (by norm_num)

#print axioms hazard
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
