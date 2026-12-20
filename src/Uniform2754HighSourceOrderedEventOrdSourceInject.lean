import Uniform2754HighSourceOrderedEventOrdSourceOriented

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem image_count (k : Fin 3) {a n : ℕ} (hi : a+n ≤ 46)
    (H P : Ticket → Prop) (S : Finset ℕ) (code : Ticket → ℕ)
    (stable : ∀ x, H x → ∀ b : Bits n, H (Wide.replace x a b))
    (mem : ∀ x, H x → P x → code x ∈ S)
    (inj : ∀ x y, H x → P x → H y → P y → code x = code y →
      read (Event.path k x) a n = read (Event.path k y) a n) :
    (univ.filter (fun x => H x ∧ P x)).card * 2^n ≤ (univ.filter H).card * S.card := by
  rw [← bitCount n,← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn (fun z : Ticket × Bits n => (Wide.replace z.1 a z.2,code z.1))
  · simp only [Set.MapsTo,Finset.mem_coe,mem_product,mem_univ,mem_filter,true_and,and_true]
    rintro ⟨x,b⟩ hx
    exact ⟨stable x hx.1 b,mem x hx.1 hx.2⟩
  simp only [Set.InjOn,Finset.mem_coe,mem_product,mem_univ,mem_filter,true_and,and_true]
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
  obtain ⟨hr,hc⟩ := Prod.mk.inj he
  have hb := Wide.extract k x a b hi
  change Wide.replace x a b = Wide.replace y a c at hr
  rw [hr,Wide.extract k y a c hi] at hb
  subst c
  exact Prod.ext (Wide.replaceInj k x y a b hi hr (inj x y hx.1 hx.2 hy.1 hy.2 hc)) rfl

#print axioms image_count
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
