import Uniform2754ChainOrderedProofMixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

abbrev Booking (A : Finset (Fin n)) (m : ℕ) := Bool × (↥A ↪ Fin m)

theorem book (c : Clock xs) (S F : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (nn : ∀ a ∈ F, 0 ≤ R a) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (m : ℕ) (T : Booking (S ∪ F) m → Fin n → ℕ) (Y : Booking (S ∪ F) m → Fin n → Site)
    (A : Bucket n → Prop)
    (cover : ∀ X, A X → ∃ w : Booking (S ∪ F) m,
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)) :
    probability A ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * m.descFactorial (S ∪ F).card *
      ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) := by
  let tested := fun w : Booking (S ∪ F) m => fun X =>
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)
  let p := probability (Reentry.Uniform2754.HighSource.history v.H) *
      Reentry.Uniform2754.HighSource.sizeFactor xs.length * ∏ a ∈ owners xs, v.unit a
  let q := ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a)
  refine (bucketUnion A univ tested (fun _ => p*(1/2)*q) ?_ ?_).trans ?_
  · intro X a
    obtain ⟨w,hw⟩ := cover X a
    exact ⟨w,mem_univ _,hw⟩
  · intro w _
    by_cases ex : ∃ X, tested w X
    · obtain ⟨_,_,s,f⟩ := ex
      exact (probMono (fun X (a : tested w X) => a.1)).trans
        (mixedSlot v c w.1 S F D (T w) (Y w) R hh last hb e s f)
    have z : tested w = fun _ => False := by
      funext X
      exact propext ⟨fun g => ex ⟨X,g⟩,False.elim⟩
    have hp : 0 ≤ p := (probNN _).trans (markedBound v hh (by omega) hb e)
    have hq : 0 ≤ q := mul_nonneg (prod_nonneg (fun a _ => by unfold recent; positivity)) (prod_nonneg nn)
    rw [z,show probability (fun _ : Bucket n => False)=0 by simp [probability,avg,Masks.ind]]
    positivity
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul]
  push_cast
  unfold p q
  exact le_of_eq (by ring)
#print axioms book
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
