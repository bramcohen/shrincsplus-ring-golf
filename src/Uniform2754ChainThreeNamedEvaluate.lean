import Uniform2754ChainThreeNamedAdmit

/-!
New module (no old counterpart). The evaluation step of `docs/reduction/ThreeGridNamedAccounts.md`,
section "From the local lemma to the opening fold", item 3 (second half): `idleTag`,
`idleTagEq` and `evaluateIdle` with the opening `Idle.total` replaced by the named opening
`Named.opening = ∏ i, Named.debit … i (a i)`.

The proofs are those of `CompleteIdleBins`, unchanged except for the opening. The only new input
is nonnegativity of the named prices (`rfnn`), needed for `Named.openingNN` in place of
`unusedNN`. Hypotheses are jointly satisfiable: those of `evaluateIdle`, and `rfnn` holds for
`Rf i p = (S i).card * 2^44` and for every price certified by `FirstUse` (its field `low`).
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false
variable {n B s : ℕ}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {g : ℕ} {S : Fin n → Finset Seed} {c : Fin n → Account} {q f : ℕ}
    {M : Policies}

open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

namespace Named
variable {Nm : Finset (Fin n)} {Rf : Fin n → Lane → ℚ} {d : Fin n → ℚ}

/-- The named opening: the product of the named debits at the start lanes. -/
def opening (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (a : Lanes n) :=
  ∏ i,debit Nm Rf d S c s i (a i)

/-- `idleTag` with the named charge. -/
def tag (Nm : Finset (Fin n)) (Rf : Fin n → Lane → ℚ) (d : Fin n → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ) (bs : List ℕ)
    (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * charge Nm Rf d S c s g bs j.1.all j.1.live E j.2) * markedRate bs j.2

theorem debitNN (nn : ∀ i,0 ≤ d i) (good : ∀ i,sound (c i)) (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p)
    (i : Fin n) (l : Lane) : 0 ≤ debit Nm Rf d S c s i l := by
  unfold debit
  split
  · rename_i hn
    split
    · exact Nat.cast_nonneg _
    exact rfnn i hn l
  unfold Idle.debit
  split
  · exact Nat.cast_nonneg _
  unfold Density.debit
  split
  · exact mul_nonneg (nn i) (by positivity)
  exact solvent (good i) _ _ _

theorem openingNN (nn : ∀ i,0 ≤ d i) (good : ∀ i,sound (c i)) (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p)
    (a : Lanes n) : 0 ≤ opening Nm Rf d S c s a :=
  prod_nonneg fun i _ => debitNN nn good rfnn i (a i)

/-- `idleTagEq` with the named opening. -/
theorem tagEq {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    tag Nm Rf d S c s g bs E j = opening Nm Rf d S c s (taggedStart g bs j) *
      (chainCost g bs (taggedRoute g bs j) * j.1.cost E) := by
  have sub : j.1.live⊆j.1.all := j.1.property
  unfold tag charge Archive.rate taggedRoute Archive.route
  rw [if_pos sub,routeCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  unfold opening taggedStart Archive.initial Teams.cost
  ring

/-- **namedEvaluate**: `evaluateIdle` with the named opening. -/
theorem evaluate (nn : ∀ i,0 ≤ d i) (rfnn : ∀ i∈Nm,∀ p,0 ≤ Rf i p) {H : Fin n → Bool}
    {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (good : ∀ i,sound (c i))
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,tag Nm Rf d S c s g bs E j ≤ ∑ a∈A,opening Nm Rf d S c s a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (openingNN nn good rfnn a))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [tagEq dates (valid j p),e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

end Named
end Coins.Account

#print axioms Coins.Account.Named.debitNN
#print axioms Coins.Account.Named.openingNN
#print axioms Coins.Account.Named.tagEq
#print axioms Coins.Account.Named.evaluate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
