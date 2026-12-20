import Uniform2754HighSourceOrderedEventOrdNegativeParents
import Uniform2754HighSourceOrderedEventOrdNegativeLaw
import Uniform2754HighSourceOrderedEventOrdNegativeUnion

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H initial : Ticket → Prop) (D : Finset ℕ) {t : ℕ}

def noAlias (y : Ticket) : Prop :=
  H y ∧ ¬initial y ∧ ∀ d ∈ D, (Event.path k y).site d ∉ aliases k x d

theorem noAlias_exposed (hx : Exposed k t H) (hi : Exposed k t (fun y => ¬initial y))
    (hd : ∀ d ∈ D, d < t) (ht : t ≤ 46) :
    Exposed k t (noAlias k x H initial D) := by
  intro a ha n y b hy
  refine ⟨hx a ha n y b hy.1,hi a ha n y b hy.2.1,?_⟩
  intro d h
  rw [Wide.start k y a b ((hd d h).le.trans ha) ((hd d h).le.trans ht)]
  exact hy.2.2 d h

/-- K may retain helpers who hit a candidate parent but failed its actual test. -/
theorem retained_law (K : Ticket → Prop)
    (lo : ∀ y, noAlias k x H initial D y → K y) (hiK : ∀ y, K y → H y)
    (hd : ∀ d ∈ D, d < t) (ht : t ≤ 46)
    (hi : probability (fun y => H y ∧ initial y) ≤ probability H * (1/16))
    (hday : ∀ d ∈ D, SiteLaw k H d (1/2048))
    (hnow : SiteLaw k H t (1/2048)) :
    SiteLaw k K t (2/2048) := by
  let bad := fun d y => d ∈ D ∧ (Event.path k y).site d ∈ aliases k x d
  have hb : ∀ d < 46, probability (fun y => H y ∧ bad d y) ≤ probability H * (2/2048) := by
    intro d _
    by_cases h : d ∈ D
    · simp only [bad,h,true_and]
      apply (hday d h (aliases k x d)).trans
      apply mul_le_mul_of_nonneg_left _ (probNN _)
      have : ((aliases k x d).card : ℚ) ≤ 2 := by exact_mod_cast aliases_card k x d
      linarith
    have nn := mul_nonneg (probNN H) (by norm_num : (0 : ℚ) ≤ 2/2048)
    apply le_trans _ nn
    simp [bad,h,probability,Contacts.Masks.ind,avg]
  have hs := survivors H K initial bad hi hb (fun y hy hn hv => lo y
    ⟨hy,hn,fun d h a => hv d ((hd d h).trans_le ht) ⟨h,a⟩⟩)
  have hm : probability H ≤ 2 * probability K := by linarith [probNN H]
  intro S
  apply le_trans _ ((hnow S).trans _)
  · exact probMono fun y h => ⟨hiK y h.1,h.2⟩
  change probability H * _ ≤ probability K * _
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℚ) S.card) (by norm_num : (0 : ℚ) ≤ 1/2048)
  apply (mul_le_mul_of_nonneg_right hm nn).trans
  exact le_of_eq (by ring)

theorem miss_law (hd : ∀ d ∈ D, d < t) (ht : t ≤ 46)
    (hi : probability (fun y => H y ∧ initial y) ≤ probability H * (1/16))
    (hday : ∀ d ∈ D, SiteLaw k H d (1/2048))
    (hnow : SiteLaw k H t (1/2048)) :
    SiteLaw k (noAlias k x H initial D) t (2/2048) :=
  retained_law k x H initial D _ (fun _ h => h) (fun _ h => h.1) hd ht hi hday hnow

#print axioms retained_law
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
