import Uniform2754OutsideTripleInteriorFutureProbe
import Uniform2754OutsideTripleFutureRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
variable {k : Fin 3} {t n : ℕ} {r : Ticket} {W : Bucket n → ℚ}
open Function
private theorem unused {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    {i : Fin n} (hi : i ∈ S) : ∀ z ∈ L, z.2 ≠ i := by
  induction ok with
  | start => simp
  | add _ _ _ ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|l
    · exact (mem_erase.mp hi).1.symm
    exact ih (mem_erase.mp hi).2 _ l

def Local (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (i : Fin n) (e : Token) (ρ : ℚ) :=
  ∀ a, (∑ x, if present k t r e x then W (update a i x) else 0) ≤
    ρ * ∑ x, W (update a i x)

theorem localized {S : Finset (Fin n)} {L : History n} (ok : Available S L)
    {i : Fin n} (hi : i ∈ S) {e : Token} {ρ : ℚ} (rate : Local k t r W i e ρ) :
    mass W (seen k t r ((e,i)::L)) ≤ ρ * mass W (seen k t r L) := by
  unfold mass
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : seen k t r L (update a i x) ↔ seen k t r L a := by
    unfold seen
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (unused ok hi z hz)]
  have extn (x : Ticket) :
      seen k t r ((e,i)::L) (update a i x) ↔ present k t r e x ∧ seen k t r L a := by
    rw [←stable x]
    simp [seen]
  by_cases h : seen k t r L a
  · simpa only [extn,stable,h,and_true,if_true] using rate a
  simp only [extn,stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]


private theorem shallow {c x : ℕ} (h : c < 5) {w : Ticket}
    (p : present k t r (c,x) w) : At k t r (c,x) w := by
  obtain ⟨⟨d,z⟩,_,eq,v⟩ := p
  have hi : d ≤ 5 := by simp [group] at eq; omega
  rw [show group (d,z) = (d,z) by simp [group,min_eq_right hi,Nat.sub_eq_zero_of_le hi]] at eq
  rw [←eq]
  exact v

private theorem deep {x : ℕ} {w : Ticket}
    (p : present k t r (5,x) w) :
    ∃ a : Fin 5, block k t r (5+a.val) a.val (x * Geometry.size a.val - Geometry.size a.val / 2) w := by
  obtain ⟨⟨d,z⟩,mem,eq,v⟩ := p
  have top := ((mem_tokens _).mp mem).1
  change d < 10 at top
  simp [group] at eq
  have lo : 5 ≤ d := by omega
  refine ⟨⟨d-5,by omega⟩,z,?_,?_,?_⟩
  · interval_cases d <;> norm_num [Geometry.size] at eq ⊢ <;> omega
  · interval_cases d <;> norm_num [Geometry.size] at eq ⊢ <;> omega
  · dsimp only
    rw [show 5+(d-5)=d by omega]
    exact v

set_option linter.constructorNameAsVariable false in
theorem localRate (early : 10 ≤ t) (late : t ≤ 27)
    (pos : ∀ a,0 ≤ W a)
    (invar : ∀ a : Bucket n, ∀ j, ∀ s, s+22 ≤ 44 → ∀ x y, Window.same k s x y →
      W (update a j x) = W (update a j y)) :
    ∀ i, ∀ e ∈ short, Local k t r W i e ((mult e:ℚ)/2047) := by
  rintro j ⟨c,x⟩ mem a
  have h := ((mem_short _).mp mem).1
  change c < 6 at h
  by_cases lo : c<5
  · have rate : Repair.Local k t r W j (c,x) (1/2047) := by
      refine stable (s:=t-10+c) (by dsimp;omega) (by omega) pos ?_
      intro b y z _ u
      exact (invar b j (t-10+c) (by omega) y z u).le
    rw [show (mult (c,x):ℚ)=1 by simp [mult,show c ≠ 5 by omega]]
    refine le_trans (sum_le_sum ?_) (rate a)
    intro w _
    split
    · rename_i g
      rw [if_pos (shallow lo g)]
    exact ite_nonneg (pos _) le_rfl
  have eq : c=5 := by omega
  subst c
  let B := fun i : Fin 5 => block k t r (5+i.val) i.val (x * Geometry.size i.val - Geometry.size i.val / 2)
  let f := fun w => W (update a j w)
  refine (coverCost (present k t r (5,x)) B f (fun _ => pos _) (fun _ p => deep p)).trans ?_
  have cost (i : Fin 5) : (∑ w, if B i w then f w else 0) ≤
      (2^i.val/2047:ℚ) * ∑ w,f w := by
    refine blockPrice (s:=t-10+5) (by omega) (by omega) (by omega) f (fun _ => pos _) ?_
    intro w z h
    exact (invar a j (t-10+5) (by omega) w z h).le
  refine (sum_le_sum (fun i _ => cost i)).trans ?_
  rw [←sum_mul]
  exact le_of_eq (congrArg (fun q : ℚ => q * ∑ w,f w)
    (show (∑ i : Fin 5,(2^i.val/2047:ℚ)) = mult (5,x)/ (2047:ℚ) by
      norm_num [Fin.sum_univ_succ,mult]))
#print axioms localRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
