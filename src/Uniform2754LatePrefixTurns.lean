import Uniform2754LatePrefixThin
import Uniform2754HighSourceTurnExact

/-! On a product history, specifying any subset of fresh turns costs
one half per lane, also when the chosen turns depend on the target.
Thinning retains the marked subset and counts anonymous survivors. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 15000
namespace Prefix

variable {t : ℕ} (H : Fin n → Ticket → Prop) (K : Finset (Fin n))

def prescribe (t : ℕ) (turns : Fin n → Bool) (i : Fin n) (y : Ticket) :=
  H i y ∧ (i ∈ K → Event.turn y t = turns i)

theorem prescribe_mem (turns : Fin n → Bool) {i : Fin n} (mem : i ∈ K) :
    prescribe H K t turns i = (fun x => H i x ∧ Event.turn x t = turns i) := by
  funext x
  simp [prescribe,mem]

theorem prescribe_off (turns : Fin n → Bool) {i : Fin n} (mem : i ∉ K) :
    prescribe H K t turns i = H i := by
  funext x
  simp [prescribe,mem]

theorem prescribe_prob (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (turns : Fin n → Bool) :
    probability (history (prescribe H K t turns)) =
      probability (history H) * (1/2)^K.card := by
  rw [historyProb, historyProb, ←prod_sdiff (subset_univ K),
    ←prod_sdiff (subset_univ K) (f:=fun i => probability (H i)),mul_assoc]
  have off : ∏ i ∈ univ \ K, probability (prescribe H K t turns i) =
      ∏ i ∈ univ \ K, probability (H i) := by
    apply prod_congr rfl
    intro i hi
    rw [prescribe_off _ _ _ (mem_sdiff.mp hi).2]
  rw [off,←prod_const,←prod_mul_distrib]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i mem
  rw [prescribe_mem _ _ _ mem]
  exact turnExact (ready i mem) hi (turns i)

theorem prescribe_ready (hi : t < 46) (ready : ∀ i, Exposed k t (H i))
    (turns : Fin n → Bool) (i : Fin n) :
    Exposed k (t+1) (prescribe H K t turns i) := by
  by_cases mem : i ∈ K
  · rw [prescribe_mem _ _ _ mem]
    exact ((ready i).later (Nat.le_succ t)).both (exposedDir k hi (turns i))
  · rw [prescribe_off _ _ _ mem]
    exact (ready i).later (Nat.le_succ t)

def thinBits (c : Bool) (S : Finset (Fin n)) (i : Fin n) : Bool :=
  if i ∈ S then c else !c

theorem thin_exact (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (c : Bool) (M : Finset (Fin n)) (sub : M ⊆ K)
    (f : Finset (Fin n) → ℕ → ℚ) :
    ∑ S ∈ K.powerset, probability (history (prescribe H K t (thinBits c S))) *
        f (S ∩ M) (S \ M).card =
      probability (history H) * (1/2)^K.card *
        ∑ T ∈ M.powerset, ∑ a ∈ range (K.card-M.card+1),
          ((K.card-M.card).choose a : ℚ) * f T a := by
  simp_rw [prescribe_prob H K hi ready]
  rw [←mul_sum, thinMarked K M sub f]
  simp only [nsmul_eq_mul]

theorem thin_spec (c : Bool) (S : Finset (Fin n)) (sub : S ⊆ K)
    (y : Fin n → Ticket) :
    history (prescribe H K t (thinBits c S)) y ↔
      history H y ∧ K.filter (fun i => Event.turn (y i) t = c) = S := by
  constructor
  · intro h
    refine ⟨fun i => (h i).1,?_⟩
    ext i
    by_cases mem : i ∈ K
    · rw [mem_filter, (h i).2 mem, thinBits]
      by_cases e : i ∈ S <;> cases c <;> simp [e,mem]
    · simp [mem,show i ∉ S from fun h => mem (sub h)]
  · rintro ⟨h,rfl⟩ i
    refine ⟨h i,fun mem => ?_⟩
    unfold thinBits
    cases c <;> cases e : Event.turn (y i) t <;> simp [e,mem]

#print axioms thin_exact
#print axioms thin_spec
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
