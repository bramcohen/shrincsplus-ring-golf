import Uniform2754OutsideTripleReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

abbrev Extra (k : Fin 3) := Vector11 × PhysicalRanks.Column × Event.Other k
def free (k : Fin 3) : ℚ := Fintype.card (Extra k) * (2:ℚ)^44

theorem free_count (k : Fin 3) : (Fintype.card Ticket:ℚ) = Event.width k * free k := by
  rw [Fintype.card_congr (draw k)]
  change (Fintype.card (Core k × Extra k) : ℚ) = _
  rw [Fintype.card_prod,coreSize,free,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

private theorem via_key {X Y : Type} [Fintype Y] (T : Finset X) (f : X → Y)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x=y) : T.card ≤ Fintype.card Y := by
  rw [←card_univ]
  exact card_le_card_of_injOn f (fun _ _ => mem_univ _) h

theorem free_sparse (k : Fin 3) :
    Sparse (Event.path k) (Event.owner k) univ 0 (free k) := by
  intro T _ h
  have e : T.card ≤ Fintype.card (Extra k) := by
    apply via_key T (fun x => (draw k x).2)
    intro x hx y hy eq
    obtain ⟨own,bits⟩ := h x hx y hy
    apply (draw k).injective
    refine Prod.ext ?_ eq
    refine Prod.ext own ?_
    funext i
    exact bits i.val (Nat.zero_le _) i.isLt
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (by positivity)

def allSites (u t y : ℕ) :=
  univ.filter (fun z : Fin u × Bits t => Reentry.endpoint z.1.val t z.2 = y)

theorem allSites_le (u t y : ℕ) : (allSites u t y).card ≤ ceiling (u*2^t) := by
  refine le_trans ?_ (bandMax 0 (u*2^t) y)
  refine card_le_card_of_injOn (fun z => z.1.val*2^t + encode t z.2) ?_ ?_
  · intro z m
    have e := flatten_lt z.1.isLt z.2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa using e⟩,(mem_filter.mp m).2⟩
  · intro v _ z _ e
    dsimp only at e
    rcases lt_trichotomy v.1.val z.1.val with l|l|l
    · have := flatten_lt l v.2; omega
    · refine Prod.ext (Fin.ext l) (faithful _ ?_)
      rw [l] at e
      exact Nat.add_left_cancel e
    · have := flatten_lt l z.2; omega

def siteBudget (k : Fin 3) (t : ℕ) : ℚ :=
  ceiling (Event.width k*2^t) * free k / 2^t

theorem ticket_site (k : Fin 3) {t : ℕ} (ht : t ≤ 44) (S : Finset Ticket)
    (loc : ∀ x ∈ S, ∀ y ∈ S, (Event.path k x).site t = (Event.path k y).site t) :
    Sparse (Event.path k) blank S t (siteBudget k t) := by
  have nf : 0 ≤ free k := sparseNonneg _ (free_sparse k)
  rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · intro V sub _
    rw [subset_empty.mp sub,card_empty,Nat.cast_zero,zero_mul]
    unfold siteBudget
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) nf) (by positivity)
  have a := Partial.project (fun x => (Event.owner k x, read (Event.path k x) 0 (t-0)))
    (allSites (Event.width k) (t-0) ((Event.path k y).site t).val)
    (free_sparse k) (subset_univ S) (Nat.zero_le t) ht (by
      intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have z := position (Event.path k x) 0 t
      rw [zero_add,loc x hx y hy] at z
      exact z.symm) (fun _ _ _ _ eq => Prod.mk.inj eq)
  apply sparseMono _ a (Subset.refl _)
  rw [Nat.sub_zero]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (allSites_le ..)) nf) (by positivity)

theorem half_child {X : Type} {p : X → Path} {S T : Finset X} {b : Bool}
    {t : ℕ} {M : ℚ} (old : Sparse p blank S t M) (sub : T ⊆ S) (ht : t < 44)
    (fixed : ∀ x ∈ T, (p x).dir t = b) :
    Sparse p blank T (t+1) (M/2) := by
  intro V s a
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<2),mul_assoc,←pow_succ,
    show 44-(t+1)+1=44-t by omega]
  apply old V (s.trans sub)
  intro x hx y hy
  refine ⟨rfl,?_⟩
  intro i l u
  rcases l.eq_or_lt with rfl|lt
  · exact (fixed x (s hx)).trans (fixed y (s hy)).symm
  exact (a x hx y hy).2 i lt u

#print axioms free_count
#print axioms ticket_site
#print axioms half_child
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
