import Uniform2754HighSourceOrderedEventOrdResetRejoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem unseen_quiet {a t : ℕ} (h : ¬seen k x z a t) (ho : ¬onS k x z t) :
    quiet k x a t z := by
  intro d hl hd
  refine ⟨fun hp => h ⟨d,hl,hd,Or.inr hp⟩,?_⟩
  rcases (show d+1 ≤ t from hd).eq_or_lt with he|he
  · exact he.symm ▸ ho
  exact fun h' => h ⟨d+1,by omega,he,Or.inl h'⟩

theorem cold_mass {a t : ℕ} (hr : Exposed k a H) (hu : a ≤ t) (ht : t < 46)
    (h0 : ∀ y, H y → quiet k x a (a+3) y) (hq : quiet k x a t z) :
    probability (sameLog k x H z a) ≤ probability (sameLog k x H z t) * 2 := by
  let B := sameLog k x H z a
  have hb : Exposed k a B := exposed k x H z hr (by omega)
  by_cases hn : 3 ≤ t-a
  · have hm := quiet_half k x B hb hn (by omega) (fun y hy => h0 y hy.1)
    apply hm.trans
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply probMono
    intro y hy
    have hy' := hy.2
    rw [Nat.add_sub_of_le hu] at hy'
    exact extend_log k x H z hy.1 hy' hq
  apply le_trans _ (show probability (sameLog k x H z t) ≤
      probability (sameLog k x H z t) * 2 by linarith [probNN (sameLog k x H z t)])
  apply probMono
  exact fun y hy => extend_log k x H z hy
    (fun d hd hu => h0 y hy.1 d hd (by omega)) hq

#print axioms cold_mass
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
