import Uniform2754ChainRepairGapAdmit
import Uniform2754ChainRepairGapPartialSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {z : Core k} {g : Fin n → Status} {e : Bool}

abbrev Cases (z : Core k) (b : Fin 11) (g : Fin n → Status) (e : Bool) :=
  Σ d : Mask, Σ l : Labeling (needMask e d) (Fin n), ShortList z b g e d l

def selected (v : Cases z b g e) := picked v.2.2

def allowed (c : ℕ) (v : Cases z b g e) (y : Row (Fin n) b) :=
  fits c v.1 ∧ ShortMask b c v.1 (selected v) y ∧ ∀ a,admits c (selected v a)

def priorCell (c : ℕ) (z : Core k) (e : Bool) (b : Fin 11)
    (r : Ranks (Fin n)) (y : Row (Fin n) b) (P : Occurrence) (x : Fin n → Core k) :=
    Masks.ind (priorDuty z b.val e x) * fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x

def localSet (c : ℕ) (v : Cases z b g e) (S : Fin n → Finset (Core k)) (a : Fin n) :=
  (S a).filter fun x => Short b.val c z x (selected v a)

theorem partialPartition (hc : c<4) {P : Occurrence}
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
    (e : Bool) (y : Row (Fin n) b) (r : Ranks (Fin n)) :
    ∑ x ∈ Fintype.piFinset S,priorCell c z e b r y P x ≤
      ∑ v ∈ univ.filter (fun v : Cases z b g e => allowed c v y),
      ∑ x ∈ Fintype.piFinset (localSet c v S),
        fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x := by
  let F := fixedCell (4*b.val+c) (b.val+1) z (put b y r) P
  have nn (x) : 0 ≤ F x := enteredPos _ _ (resamplePos P z) .. 
  let J := univ.filter (fun v : Cases z b g e => allowed c v y)
  let G (v : Cases z b g e) (x : Fin n → Core k) :=
    if x∈Fintype.piFinset (localSet c v S) then F x else 0
  have pos (v x) : 0 ≤ G v x := by unfold G;split;exact nn _;exact le_rfl
  have step (x) (h : x ∈ Fintype.piFinset S) :
      priorCell c z e b r y P x ≤ ∑ v∈J,G v x := by
    change Masks.ind _ * F x ≤ _
    by_cases h₁ : priorDuty z b.val e x
    · rw [Masks.ind,if_pos h₁,one_mul]
      by_cases h₂ : F x=0
      · exact h₂.le.trans (sum_nonneg fun _ _ => pos ..)
      obtain ⟨d,fd,l,i,m,s⟩ := partialSelect hc hp u (Fintype.mem_piFinset.mp h) h₁ h₂
      let v : Cases z b g e := ⟨d,l,i⟩
      have inc : x ∈ Fintype.piFinset (localSet c v S) :=
        Fintype.mem_piFinset.mpr fun a => mem_filter.mpr ⟨Fintype.mem_piFinset.mp h a,s a⟩
      have mem : v ∈ J := mem_filter.mpr ⟨mem_univ _,fd,m,fun a => admitShort (s a)⟩
      exact (le_of_eq (show F x=G v x from (if_pos inc).symm)).trans
        (single_le_sum (f:=fun v => G v x) (fun _ _ => pos ..) mem)
    rw [Masks.ind,if_neg h₁,zero_mul]
    exact sum_nonneg fun _ _ => pos ..
  refine (sum_le_sum step).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  unfold G
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => nn _)
#print axioms partialPartition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
