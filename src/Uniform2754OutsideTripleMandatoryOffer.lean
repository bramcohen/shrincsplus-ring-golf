import Uniform2754OutsideTripleMandatoryReserve
import Uniform2754OutsideTripleSharpCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
open Contacts Cover Batch Paths Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

/-- An off-center label is either initially pending or last released at a
specified slot.  A release from s exposes directions through s inclusive. -/
abbrev Prior := Option (ℕ × Bool)

def quote (L : ℚ) (t : ℕ) : Prior → ℚ
  | none => L
  | some (s,b) => units (t-(s+1)) b

def credit (t : ℕ) : Prior → ℕ
  | none => 0
  | some (s,b) => if t=s+10 ∧ b=true then 3 else if t=s+11 then 1 else 0

variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {M L : ℚ}
    {j s c k q : ℕ} {x : ℤ} {b : Bool} {key : X → Fin (2^k)}

def supply (p : X → Path) (key : X → Fin (2^k)) (w : Path) (S : Finset X) (M : ℚ)
    (j : ℕ) : Prior → Prop
  | none => Paired.History p key w S 0 M .pending
  | some (s,b) => s ≤ j ∧ Sparse p blank S (s+1) M ∧
      ∀ z ∈ S, Release (unitTape (p z)) w s () b

theorem arrive (hc : c ≤ 1) (endtime : j+1+c ≤ 44)
    (hu : 1 < 2^k) (lo : 11 ≤ k+(j+1+c)) (hw : (w.site 0).val < 2^k)
    (hr : ((2^k:ℕ):ℚ) / (↑(2^k-1:ℕ):ℚ) ≤ L)
    (prior : Prior) (old : supply p key w S M j prior) (sub : T ⊆ S)
    (stop : ∀ z ∈ T, marked w (p z) j c x) :
    Sparse p blank T (j+1+c) (M * (quote L (j+1+c) prior / 2048)) := by
  rcases prior with _|⟨s,b⟩
  · change Paired.History p key w S 0 M .pending at old
    have pos : 0 ≤ M := by
      have m := sparseNonneg p old.2.1
      have h : 0 < ((2^k-1:ℕ):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hu
      simpa using (le_div_iff₀ h).mp m
    by_cases h : T.Nonempty
    · obtain ⟨z,hz⟩ := h
      have fixed (v : X) (hv : v ∈ T) : (p v).site (j+1+c) = (p z).site (j+1+c) :=
        determined (stop v hv).2.2 (stop z hz).2.2
      exact sparseMono p (Partial.initialPin hw old sub trivial endtime fixed)
        (Subset.refl _) (mul_le_mul_of_nonneg_left
          ((initialRate lo hu).trans (div_le_div_of_nonneg_right hr (by norm_num))) pos)
    intro U u _
    rw [show U=∅ from eq_empty_of_forall_notMem fun y hy => h ⟨y,u hy⟩,
      card_empty,Nat.cast_zero,zero_mul,quote]
    have : 0 ≤ L := le_trans (by positivity) hr
    positivity
  obtain ⟨t,d,e⟩ := old
  exact occupied t hc endtime d sub (fun z hz => e z (sub hz)) stop

theorem quoteBudget (hL : 1 ≤ L) (t : ℕ) (a : Prior) :
    0 ≤ quote L t a ∧ quote L t a ≤ L + credit t a ∧ credit t a ≤ 3 := by
  rcases a with _|⟨s,b⟩
  · simp [quote,credit];linarith
  cases b <;> simp [quote,credit,units] <;> split_ifs <;> norm_num <;>
    first | omega | linarith

def row (q : ℕ) (L : ℚ) (t : ℕ) (g : Fin q → Prior) : Age.Branch q Unit where
  mass _ i := max 0 (quote L t (g i))
  next _ _ := ()
  excess := ∑ i,credit t (g i)
  pos _ _ := le_max_left _ _

theorem certified (hL : 1 ≤ L) (t : ℕ) (g : Fin q → Prior) :
    Age.certified [row q L t g] L 0 := by
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  constructor
  · change (∑ i,credit t (g i)) ≤ 3*q
    exact (sum_le_sum (fun i _ => (quoteBudget hL t (g i)).2.2)).trans_eq (by simp [mul_comm])
  intro x A
  change (∑ i ∈ A,max 0 (quote L t (g i))) ≤ L * A.card + ((∑ i,credit t (g i):ℕ):ℚ)+0
  rw [add_zero,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ A,(L+(credit t (g i):ℚ)) := by
      apply sum_le_sum
      intro i _
      have h := quoteBudget hL t (g i)
      exact max_le (h.1.trans h.2.1) h.2.1
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => Nat.cast_nonneg _))

#print axioms arrive
#print axioms certified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Mandatory
