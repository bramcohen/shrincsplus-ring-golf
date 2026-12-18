import Uniform2754ChainOrderedProofBook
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


def Appointments (c : Clock xs) (S F : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (m : ℕ) (A : Bucket n → Prop) :=
    ∃ (T : Booking (S ∪ F) m → Fin n → ℕ) (Y : Booking (S ∪ F) m → Fin n → Site),
    ∀ X, A X → ∃ w : Booking (S ∪ F) m,
      slot v c w.1 (S ∪ F) (T w) (Y w) X ∧
      (∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T w a ∧ T w a ≤ 46) ∧
      (∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T w a ∧ T w a ≤ 46 ∧ bill v a (T w a) ≤ R a)

theorem orderFresh (c : Clock xs) (S pool : Finset (Fin n)) (D : Fin n → ℕ)
    (R : Fin n → ℚ) (nn : ∀ a ∈ pool, 0 ≤ R a) (sep : Disjoint S pool)
    (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (f : ℕ) (A : Bucket n → Prop) (B : Finset (Fin n) → Bucket n → Prop)
    (cover : ∀ X, A X → ∃ F ∈ pool.powersetCard f, B F X)
    (each : ∀ F ∈ pool.powersetCard f, Appointments v c S F D R (S.card+f) (B F)) :
    probability A ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (S.card+f).descFactorial S.card *
      (∏ a ∈ S, recent c D a) * orderedCost pool R f := by
  rw [orderedCost,subsetCost,mul_sum,mul_sum]
  refine bucketUnion A _ B _ cover ?_
  intro F hf
  obtain ⟨T,Y,good⟩ := each F hf
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hf
  refine (book v c S F D R (fun a ha => nn a (sub ha)) hh last hb e (S.card+f) T Y (B F) good).trans_eq ?_
  have eq := Nat.factorial_mul_descFactorial (show S.card ≤ S.card+f by omega)
  rw [show S.card+f-S.card=f by omega] at eq
  rw [card_union_of_disjoint (sep.mono_right sub),card,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_self,mul_one,←eq,Nat.cast_mul]
  ring
#print axioms orderFresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
