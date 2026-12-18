import Uniform2754WorkerThreeFour
import Uniform2754OrdinaryHistoryProbeAll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
open Contacts Batch Paths Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable (k : Fin 3) (j : ℕ) (r : Ticket) (v : Reports k j r)

def supplied : Claims := fun p => ∃ i : Fin 3, (v i).val p

theorem pooled (a : Ticket) :
    pooling k j r (append k j r v (report k j r a)) =
      combineProbe (supplied k j r v) (probe k j r a) := by
  funext p
  apply propext
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun h => ?_) i
    · simp only [append, Fin.snoc_last]
      exact Or.inr
    · simp only [append, Fin.snoc_castSucc]
      exact fun ha => Or.inl ⟨h,ha⟩
  · rintro (⟨h,hh⟩|a')
    · exact ⟨h.castSucc, by simpa only [append, Fin.snoc_castSucc] using hh⟩
    · exact ⟨Fin.last 3, by simpa only [append, Fin.snoc_last, report] using a'⟩

theorem free_le : restMass k j r v ≤ billFrom k j r (supplied k j r v) 1 := by
  rw [billStep]
  apply avgMono
  intro a
  rw [pooled, billFrom, atZero]
  generalize combineProbe _ _ = x
  have h : acceptsProbes j x → enough j x :=
    fun e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1⟩
  unfold Masks.ind
  split_ifs <;> norm_num
  all_goals tauto

/-- A missing child already supplied by a named helper is impossible.
Only tests not yet supplied are charged to the remaining helper. -/
def residual (s : Screen j) :=
  ∑ b : Bool, if supplied k j r v (.early j b) then 0 else
    ∑ T ∈ ((s.U b).filter (fun q => ¬ supplied k j r v q)).powerset,
      (-1:ℚ)^T.card * avg (fun x => tableStep k r (batchAtoms k j r b T) 11 (startVertex k x))

theorem residual_le (hj : j < 44) (s : Screen j) :
    restMass k j r v ≤ residual k j r v s := by
  apply (free_le k j r v).trans
  apply (solveProjection k j r s.U hj s.need 1 (supplied k j r v)).trans_eq
  refine sum_congr rfl fun b _ => ?_
  unfold unpaid
  split
  · rfl
  rw [signedSweep]
  refine sum_congr rfl fun T hT => ?_
  have h : ∀ q ∈ T, selected j b q :=
    fun q hq => s.need b q (mem_filter.mp (mem_powerset.mp hT hq)).1
  rw [signedRow, avoidProduct k r j b T hj h, dpPrice, pow_one]

/-- If all four guard conditions fall to the remaining helper, its
terminal site, first direction and complete guard word are forced. -/
theorem forced_guard (h : ∀ i, ¬ supplied k j r v (.last i)) (x : Ticket)
    (ok : acceptsProbes j (pooling k j r (append k j r v (report k j r x)))) :
    let a := Event.terminal k x
    let b := Event.terminal k r
    a.x = b.x ∧ a.u = b.u ∧ a.word = b.word ∧
      (a.v = b.v ∨ (a.word.a = 9 ∧ a.word.b = 13 ∧ a.word.c = 0)) := by
  rw [pooled] at ok
  have H (i : Fin 4) : Masks.supplies (Event.terminal k x) (Event.terminal k r) i :=
    (ok.2.2.2.2.1 i).resolve_left (h i)
  have G := (Masks.splitGuard (fun _ : Unit => Event.terminal k x) (Event.terminal k r)).mpr
    (fun i => ⟨(), H i⟩)
  obtain ⟨⟨_,hs⟩,⟨_,ht⟩,hu⟩ := G
  exact singletonGuard hs ht (by simpa using hu)

def upper (k : Fin 3) (j : ℕ) (choose : ∀ r, Reports k j r → Screen j) :=
  24 * ∑ s : Fin 3, avg fun r : Ticket =>
    ∑ v : Reports k j r, tripleMass k j r s v * residual k j r v (choose r v)

theorem ordered_le (hj : j < 44) (choose : ∀ r, Reports k j r → Screen j) :
    ordered k j ≤ upper k j choose := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => avgMono fun t =>
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (residual_le k j t w hj (choose t w))
      ?_) (by norm_num)
  exact prod_nonneg fun _ _ => nonnegMass ..

theorem target_of_upper {R : _root_.Uniform2754.ThreeFold.Rates} {pre terminal : ℕ → ℕ → ℚ}
    (choose : ∀ r, Reports 0 27 r → Screen 27)
    (h : upper 0 27 choose ≤ 1025/1024 * _root_.Uniform2754.ThreeFold.direct 4 27 R pre terminal) :
    _root_.Uniform2754.ThreeFold.physicalDomination 27 0 3 (firstThree (by decide)) R pre terminal :=
  target ((ordered_le 0 27 (by decide) choose).trans h)

#print axioms forced_guard
#print axioms target_of_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
