import Uniform2754ChainRepairGapPartition
import Uniform2754ChainRepairGapBoundedCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {z : Core k} {g : Fin n → Status} {P : Occurrence}

def shortQuote (c : ℕ) (z : Core k) (b : Fin 11) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) (y : Row (Fin n) b) :=
  ∑ v ∈ univ.filter (fun v : Cases z b g e => allowed c v y),
    branchFee (Event.width k) b.val c g (selected v) * V g (activeChoices (selected v)).card

def Paid (k : Fin 3) (n : ℕ) (b : Fin 11) (c : ℕ) (P : Occurrence)
    (V : (Fin n → Status) → ℕ → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A T : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (g g₀ : Fin n → Status) (d : Fin n → ℤ) (inner : Fin n) (L : Finset (Fin n)),
    Packet k A (routeOf k z) (4*b.val+c) M g d inner → Change b.val c g₀ g L →
    (∀ a,T a⊆A a) →
    ∑ x∈Fintype.piFinset T,fixedCell (4*b.val+c) (b.val+1) z s P x ≤ (∏ a,M a)*V g₀ L.card

theorem partialPaid (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
    (p : Limit4 b.val g) {V : (Fin n → Status) → ℕ → ℚ}
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (e : Bool) (y : Row (Fin n) b) (r : Ranks (Fin n)) :
    ∑ x ∈ Fintype.piFinset S,priorCell c z e b r y P x ≤
      (∏ a,M a)*shortQuote c z b V e g y := by
  refine (partialPartition hc hp u e y r).trans ?_
  rw [shortQuote,mul_sum]
  apply sum_le_sum
  intro v _
  let T := localSet c v S
  by_cases ne : ∀ a,(T a).Nonempty
  · have sub : ∀ a,T a⊆S a := fun _ => filter_subset ..
    have fit : ∀ a,∀ x∈T a, Short b.val c z x (picked v.2.2 a) :=
      fun _ _ h => (mem_filter.mp h).2
    obtain ⟨inc,d,i,q⟩ := built hn b.isLt p u ne sub v.2.2 fit
    rw [←mul_assoc,branchFee,←prod_mul_distrib]
    exact pay z _ _ _ _ _ _ d i _ q (changed p v.2.2 c) inc
  have h : Fintype.piFinset (localSet c v S)=∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x e => ne (fun a => ⟨x a,Fintype.mem_piFinset.mp e a⟩)
  rw [h,sum_empty]
  exact mul_nonneg (prod_nonneg fun a _ => (Nat.cast_nonneg _).trans
    (totalHistory (widthOK k) z.1.isLt (u a).carry.exact)) (mul_nonneg (branchPos ..) (nn ..))
#print axioms partialPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
