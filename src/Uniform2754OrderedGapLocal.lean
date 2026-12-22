import Uniform2754OrderedGapLines

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

/-- Each row can stop once the remaining contribution is covered by its scalar bound. -/
structure LocalEstimate (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (D : ℕ → ℚ) : Prop where
  pos : ∀ a,0 ≤ D a
  out : ∀ s r,0 ≤ V s r ∧ V s r ≤ D b.val
  cap : ∀ a,a < b.val → ∀ i j w,0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ D a
  last : ∀ i j w s,FitsSummary n w s → ∃ cut : ℕ,
    packed u b.val n s (clipped n (w.k+w.x) cut
      (shortCell u n b c (s.pop 0) i (V s)) (D b.val)) ≤ Q b.val i j w ∨ swell n * D b.val ≤ Q b.val i j w
  next : ∀ a,a < b.val → ∀ i j w s,FitsSummary n w s → ∃ cut : ℕ,
    packed u a n s (clipped n (w.k+w.x) cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (D a)) ≤ Q a i j w ∨ swell n * D a ≤ Q a i j w

theorem LocalEstimate.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    {D : ℕ → ℚ} (h : LocalEstimate n u b c V Q D) (hu : Width u) (hi : n≤73) (hc : c<4) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    unfold compressed
    have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
        avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
      unfold avg
      rw [sum_comm,sum_div]
      exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
    rw [linear]
    obtain ⟨cut,payment⟩ := h.last i j w _ (FitsSummary.ofDesc t)
    refine paidRow hu b.isLt t _ ?_ (h.pos b.val) ?_ payment
    · intro p;rw [shortCell,countsLoad];rfl
    intro p m
    let M := V (summary b.val g)
    let k := (atAge b.val g 0).card
    change shortCell u n b c k i M (load p false) (load p true) ≤ _
    have pos : ∀ r,0 ≤ M r := fun _ => (h.out _ _).1
    by_cases e : load p false + load p true = 0
    · rw [e,pow_zero,one_mul]
      exact (zeroShort b hc i M m t.reach.1 pos e).trans (h.out _ _).2
    have z := capLoads t m
    exact (extraShort b hc i M m t.reach.1 pos (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (h.out _ _).2 (by positivity))
  intro a ha i j g w t
  obtain ⟨cut,payment⟩ := h.next a ha i j w _ (FitsSummary.ofDesc t)
  refine paidRow hu (ha.trans b.isLt) t _ ?_ (h.pos a) ?_ payment
  · intro p;rw [countsLoad]
  intro p m
  have nn := fun i j w => (h.cap a ha i j w).1
  have le := fun i j w => (h.cap a ha i j w).2
  by_cases e : load p false + load p true = 0
  · rw [e,pow_zero,one_mul]
    exact zeroLong m t i j nn le e
  have z := capLoads t m
  exact extraLong m t i j nn le (by omega) (by omega)
#print axioms LocalEstimate.toWord
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Paired.Forest
def local57 (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ (b : Fin 11) (c : ℕ), j=4*b.val+c ∧ c<4 ∧
    ∃ (hj : 4*b.val+c<26) (V : Fin 63 → Tier → ℚ) (Q : ℕ → Paired.Scalar)
      (D : ℕ → ℚ),
      (∀ i ∈ kept57 n j,∀ s,0 ≤ V i s) ∧
      (∀ i ∈ kept57 n j,∃ (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11),
        ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
          (forecast n k (4*b.val+c) s) (V i s)) ∧
      Single.LocalEstimate n (Event.width k) b c
        (fun g r => ∑ i ∈ kept57 n j,V i (grouping n c g r)) Q D ∧
      commonPrice k n * (Load.unitCap k * Paired.starting (Event.width k) n false (Q 0)) ≤ q

theorem local57.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} {j : ℕ} (h : local57 k n j q) :
    smallGap k n j ≤ q := by
  rw [smallGap_eq]
  obtain ⟨b,c,rfl,hc,hj,V,Q,D,nn,e,x,z⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) z
  let S := kept57 n (4*b.val+c)
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  refine Single.poolPrice (lengthEvent _) S
    (fun i g r => V i (grouping n c (Single.summary b.val g) r)) (by omega) hc
    (fun _ _ _ _ h => h.1.1.1) (fun i h _ _ => nn i h _) ?_ Q (x.toWord hu hi hc)
  intro i h
  obtain ⟨w,hw,t⟩ := e i h
  exact menuPaid lo hi hj hc w hw (V i) t

theorem before_of_local
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      individual57 k n j (fee57 k n j) ∨ local57 k n j (fee57 k n j)) :
    BeforePaid gapFee := by
  apply EarlyGap.paid
  apply gapFee_covered
  intro k n lo hi a j hj
  exact (lines k n lo hi a j hj).elim (individual57.bound lo hi) (local57.bound lo hi)

#print axioms before_of_local
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
