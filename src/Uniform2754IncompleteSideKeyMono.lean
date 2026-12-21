import Uniform2754IncompleteSideRoot
import Uniform2754IncompleteSideCertificate
namespace Uniform2754.SideEval
set_option maxHeartbeats 1400000

theorem paidMono (L stop j x h i : Nat) {c d H : Nat} (ht : h ≤ H) (le : c ≤ d) :
    paid L stop j x h i c ≤ paid L stop j x H i d := by
  induction h generalizing i c d H with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    cases H
    · omega
    simp only [paid]
    by_cases e : d ≤ count L stop j x i ∨ j ≤ i
    · rw [if_pos e,if_pos (by omega)]
      exact Nat.mul_le_mul_right _ le
    rw [if_neg e]
    split
    · rename_i small
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show c ≤ count L stop j x i by omega))
        (Nat.le_add_right _ _)
    exact Nat.add_le_add_left (ih _ (Nat.le_of_succ_le_succ ht) (Nat.sub_le_sub_right le _)) _

theorem feeMono (L h p stop b : Nat) {m m' c d v v' H : Nat} (ht : h ≤ H)
    (age : m ≤ m') (cap : c ≤ d) (le : v ≤ v') :
    fee m' L h c p stop b v ≤ fee m L H d p stop b v' := by
  simp only [fee]
  split
  · rw [if_pos (by omega)]
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul _ le
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (paidMono _ _ _ _ _ _ ht cap)) _
  exact Nat.zero_le _

inductive RowOrder : List (Nat × Row) → List (Nat × Row) → Prop where
  | nil : RowOrder [] []
  | cons {b u v xs ys} : (∀ a, Row.read u a ≤ Row.read v a) → RowOrder xs ys →
      RowOrder ((b,u)::xs) ((b,v)::ys)

theorem RowOrder.filterAt {xs ys} (p : RowOrder xs ys) (hi : Nat) :
    RowOrder (xs.filter fun u => decide (start u.1 ≤ hi))
      (ys.filter fun u => decide (start u.1 ≤ hi)) := by
  induction p with
  | nil => exact .nil
  | @cons b u v xs ys h _ ih =>
    by_cases e : start b ≤ hi
    · simp only [List.filter_cons, e, decide_true, if_true]
      exact .cons h ih
    simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false]
    exact ih

theorem RowOrder.tallies {xs ys} (p : RowOrder xs ys) (f g : Nat → Nat → Nat)
    (hi a : Nat) (mono : ∀ b u v, u ≤ v → f b u ≤ g b v) :
    tally a (charges f hi xs) ≤ tally a (charges g hi ys) := by
  induction p with
  | nil => exact Nat.le_refl _
  | @cons b u v xs ys h _ ih =>
    simp only [charges,List.map_cons,tally] at ih ⊢
    apply Nat.add_le_add _ ih
    split
    · exact mono _ _ _ (h _)
    exact Nat.le_refl _

theorem evaluateMono (gap stop scale : Nat) (f g : Nat → Nat → Nat)
    (mono : ∀ b u v, u ≤ v → f b u ≤ g b v) :
    evaluate start f gap stop scale ≤ evaluate start g gap stop scale := by
  have go (n : Nat) :
      let x := build start f gap stop scale n
      let y := build start g gap stop scale n
      (∀ a, x.row.read a ≤ y.row.read a) ∧ RowOrder x.pending y.pending := by
    induction n with
    | zero => exact ⟨fun _ => Nat.le_refl _,.nil⟩
    | succ n ih =>
      let r := stop-(n+1)
      have live := (RowOrder.cons (b := r+1) ih.1 ih.2).filterAt (r+gap)
      exact ⟨fun a => Nat.add_le_add_left (live.tallies f g _ a mono) 0,live⟩
  exact (go stop).1 0

theorem blockMono (L h p scale first n : Nat) {m m' c d H : Nat}
    (ht : h ≤ H) (age : m ≤ m') (cap : c ≤ d) :
    block m' L h c p scale first n ≤ block m L H d p scale first n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [block,block,pair,pair]
    refine Nat.add_le_add ih (Nat.mul_le_mul ?_ ?_) <;>
      exact evaluateMono _ _ _ _ _ (fun b _ _ le => feeMono _ _ _ _ b ht age cap le)

def Key.restrict {m m' L h H c d : Nat} (a : Key m L H d)
    (ht : h ≤ H) (age : m ≤ m') (cap : c ≤ d) : Key m' L h c :=
  ⟨a.price,a.bits,a.amount,a.positive,a.length,
    Nat.le_trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) ht)) a.width,
    Nat.le_trans (blockMono L h a.price _ _ _ ht age cap) a.bound⟩

def Key.weaken {m m' L h c d : Nat} (a : Key m L h d) (age : m ≤ m') (cap : c ≤ d) :
    Key m' L h c :=
  a.restrict (Nat.le_refl h) age cap

#print axioms blockMono
#print axioms Key.restrict
#print axioms Key.weaken
end Uniform2754.SideEval
