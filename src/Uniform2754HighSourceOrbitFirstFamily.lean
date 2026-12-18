import Uniform2754HighSourceOrbitFirstFresh
import Uniform2754HighSourceOrbitFirstGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2500
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def update (H : Family n) (a : Fin n) (P : Ticket → Prop) : Family n :=
  fun b y => H b y ∧ (b=a → P y)

theorem updateMass (H : Family n) (a : Fin n) (P : Ticket → Prop) (v : ℚ)
    (hit : probability (fun x => H a x ∧ P x) ≤ probability (H a)*v) :
    probability (history (update H a P)) ≤ probability (history H)*v := by
  have u := historyHit {a} {a} (Subset.refl _) H (fun _ => P) (fun _ => v)
    (by intro i hi;rw [mem_singleton] at hi;subst i;exact hit)
  rw [prod_singleton] at u
  refine le_trans (probMono ?_) u
  intro b m
  refine ⟨fun i => (m i).1,?_⟩
  intro i hi
  exact mem_filter.mpr ⟨hi,(m i).2 (mem_singleton.mp hi)⟩

def rateTest (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (H : Family n) (a : Fin n)
    (z : Spot) (v : ℚ) :=
  probability (fun x => H a x ∧ matched f k t g z x) ≤ probability (H a)*v

theorem gateFromHistory (k : Fin 3) {o A c : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ A)
    {r : Fin n → Spot → ℚ} (hr : ∀ a z,0 ≤ r a z) (v : Fin n → ℚ)
    (F : Finset (Fin n)) (D : Finset Spot) (cost : ∀ i ≤ D.card, orderedCost F v i ≤ A*o^i)
    (ys : List (Fin n)) (distinct : ys.Nodup) (T : Finset (Fin n)) (rem : T \ ys.toFinset = F)
    (H : Family n) (P : Bucket n → Prop) (cov : ∀ b, P b → history H b)
    (s : Finset Spot) (ss : s ⊆ D)
    (seen : ∀ a∈ys, ∀ x∈D,rateTest f k t g H a x (r a x))
    (fresh : ∀ a∈F, ∀ x∈D,rateTest f k t g H a x (v a))
    (pay : probability (history H)*A ≤ c) :
    gate f k t g o r ys P T s c := by
  induction ys generalizing H P s T c with
  | nil =>
    rw [gate]
    simp only [List.toFinset_nil,sdiff_empty] at rem
    subst T
    have z := freshPrice (f:=f) (t:=t) (g:=g) k H s F v (fun a u x l => fresh a u x (ss l))
    refine le_trans (b:=charge f k t g (history H) F s) ?_ ?_
    · exact probMono fun b m => ⟨cov b m.1,m.2⟩
    refine z.trans ?_
    have h := mul_le_mul_of_nonneg_left (cost _ (card_le_card ss)) (probNN (history H))
    rw [←mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right pay (pow_nonneg ho _))
  | cons a ys ih =>
    rw [gate]
    have eq : T.erase a \ ys.toFinset=F := by
      rw [←rem]
      ext x
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp distinct
    have before := fun i (u : i∈ys) => seen i (List.mem_cons_of_mem _ u)
    refine ⟨ih nd _ eq H P cov s ss before fresh pay,?_⟩
    intro x hx
    let m := matched f k t g x
    let H' := update H a m
    have keep (j : Fin n) (aj : j ≠ a) : H' j=H j := by
      funext y; exact propext ⟨fun v => v.1,fun v => ⟨v,fun h => (aj h).elim⟩⟩
    refine ih nd _ eq H' _ ?_ _ ((erase_subset x s).trans ss) ?_ ?_ ?_
    · intro b e j
      refine ⟨cov b e.1 j,?_⟩
      intro h
      subst j
      exact e.2
    · intro j hj y hy
      have aj : j ≠ a := by intro u;subst j;contradiction
      unfold rateTest
      rw [keep j aj]
      exact before j hj y hy
    · intro j hj y hy
      have aj : j ≠ a := by
        rw [←eq] at hj
        exact (mem_erase.mp (mem_sdiff.mp hj).1).1
      unfold rateTest
      rw [keep j aj]
      exact fresh j hj y hy
    have b := updateMass H a m (r a x) (seen a (by simp) x (ss hx))
    refine le_trans (mul_le_mul_of_nonneg_right b ha) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right pay (hr _ _)
#print axioms gateFromHistory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
