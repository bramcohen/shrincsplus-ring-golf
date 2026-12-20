import Uniform2754HighSourceOrderedEventOrdGuardAway
import Uniform2754HighSourceOrderedEventOrdGuardCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x : Ticket) {q : ℕ}

def centers (z : Helpers q) := univ.filter (fun i => onS k x (z i) 44)

theorem true_count {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).count true = ∑ i, if f i then 1 else (0 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    cases h : f 0 <;> simp [ih,Nat.add_comm]

theorem centers_card (z : Helpers q) :
    (centers k x z).card = atCount k 44 (x,z) := by
  unfold centers atCount
  rw [true_count]
  simp only [decide_eq_true_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem kept_pos (z : Ticket) : 0 < probability (kept k x z) := by
  have hz : kept k x z z := ⟨trivial,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  unfold probability avg
  apply div_pos _ (by positivity)
  apply sum_pos' _ ⟨z,mem_univ _,?_⟩
  · intro y _
    unfold Masks.ind
    split <;> norm_num
  simp [Masks.ind,hz]

def group (z : Helpers q) (i : Fin q) := kept k x (z i)

def fixed (q c : ℕ) := guardVal (compLaw k x) (background k x) q c

theorem end_fixed (z : Helpers q) :
    probability (fun b => history (group k x z) b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) ≤
      probability (history (group k x z)) * fixed k x q (atCount k 44 (x,z)) := by
  rw [←centers_card,fixed]
  apply guard_cover k x (group k x z) (centers k x z) _ _ (fun i => kept_pos k x (z i))
    (compLaw_nonneg k x) (compLaw_sum k x) (background_nn k x) (background_sum k x)
  · intro i hi s _
    have ho := (mem_filter.mp hi).2
    apply le_of_eq
    apply Eq.trans _ (companion_law k x (z i) ho s)
    apply prob_congr
    intro y
    apply and_congr_right
    intro hy
    have he : (Event.terminal k y).x = (Event.terminal k x).x := (hy.2.2 _ le_rfl).mpr ho
    rw [atoms,companion_exact he,atomSet_eq]
  intro i hi s hs
  exact away_law k x (z i) (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) s hs

#print axioms end_fixed
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
