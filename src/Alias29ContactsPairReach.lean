import Alias29ContactsPairCohort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H]
theorem reachable (u b : ℕ) (x : Bits 4) (i j : Bool) (g : H → Status)
    (h : Restrict b g) {F G : Local H}
    (p : ∀ i j k, Restrict (b+1) k → F i j k ≤ G i j k) :
    linear u b x defer F i j g ≤ linear u b x defer G i j g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  have o := persist h (onlyFour y) (fun t => noIdle (y:=picked y t) (s:=g t)
    (u:=u) (f:=stencil b x) (l:=role l t) (List.get_mem ..))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _ o) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)

structure Rows (u : ℕ) (Q : Quotes H) : Prop where
  exit : ∀ i j g, Restrict 11 g → average finalFee i j g ≤ Q 11 i j g
  step : ∀ b, b<11 → ∀ i j g, Restrict b g →
      avg (fun f => linear u b f defer (Q (b+1)) i j g) ≤ Q b i j g

theorem replay (u : ℕ) (Q : Quotes H) (t : Rows u Q) (n : ℕ) (hn : n≤11)
    (i j : Bool) (g : H → Status) (h : Restrict (11-n) g) :
    expected u defer finalFee n i j g ≤ Q (11-n) i j g := by
  induction n generalizing i j g with
  | zero => rw [expectedZero];exact t.exit _ _ _ h
  | succ n ih =>
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachable _ _ _ _ _ _ h
    rw [show 11-(n+1)+1=11-n by omega]
    exact ih (by omega)

def exactFee (u : ℕ) : Quotes H := fun b => expected u defer finalFee (11-b)

theorem exactProof (u : ℕ) : Proof u defer finalFee (H:=H) (exactFee u) := by
  refine ⟨finiteGuard _ _ safeDefer,?_,?_⟩
  · intro i j g
    simp [exactFee,expectedZero]
  intro b hb i j g
  rw [exactFee,exactFee,show 11-b=11-(b+1)+1 by omega, expectedSucc _ _ _ _ (by omega),
    show 11-(11-(b+1)+1)=b by omega]

theorem limit (k : Fin 3) (n : ℕ) (seen : Bool) (Q : Quotes (Fin n))
    (p : Rows (Event.width k) Q) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * normalized (Event.width k) seen Q := by
  refine (combine k n seen (exactProof _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply replay _ _ p 11 (by decide)
  constructor
  · intro j;unfold rootGroup;split <;> trivial
  intro j l _ _ h
  unfold rootGroup at h
  split at h <;> exact (h rfl).elim

#print axioms limit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
