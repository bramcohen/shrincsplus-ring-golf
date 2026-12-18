import Uniform2754ChainRepairClear
import Uniform2754ChainRepairPhysicalDelivery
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins.Account
open Paired
variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape}

def endPayment (T K : Finset (Fin n)) (c : Fin n → Account) (E : ℕ → ℕ → ℚ) :=
  if K⊆T then (∏ i,(c i).fee (decide (i∈T)))*E K.card (T.card-K.card) else 0

theorem clear (h : B≤44) {c : Fin n → Account} {E : ℕ → ℕ → ℚ}
    (m : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (d : ∀ i,∀ U ⊆ S i,valid (goal B t) 36 U (c i))
    (key : ∀ i,i∈K ↔ (c i).hot=true)
    (small : ∀ i∉T,c i=.ordinary .fresh → ((S i).card:ℚ)≤2^46) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ endPayment T K c E := by
  unfold endPayment
  split
  · rename_i j
    apply paidUsing h j _ (fun i => low (d i _ (Subset.refl _)) _) _ m pos
    · intro i
      have eq : (orient T K i).live=(c i.val).hot := by
        rw [orient];split
        · exact ((key _).mp (by assumption)).symm
        rename_i l
        exact (Bool.eq_false_iff.mpr (mt (key _).mpr l)).symm
      have plain : orient T K i=.pending ∨ orient T K i=.centered := by
        rw [orient];split <;> simp
      rw [decide_eq_true i.property]
      apply deliver (d i.val _ (filter_subset _ _)) _ plain _ eq
      intro x p
      exact (mem_filter.mp p).2.trans ((key _).trans (iff_of_eq (congrArg (·=true) eq.symm)))
    intro i ni
    rw [decide_eq_false ni]
    exact unused (d i _ (Subset.refl _)) (small i ni)
  rename_i j
  simp [zeroIfMissing j,avg]
#print axioms clear
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

