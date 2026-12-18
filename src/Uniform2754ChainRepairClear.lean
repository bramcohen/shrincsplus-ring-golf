import Uniform2754ChainRepairCredit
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


namespace Coins
open Paired
variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape}

theorem zeroIfMissing (h : ¬K⊆T) : renewCount B S T K v t=0 := by
  have empty (b : Aux) (x : Fin n → Seed) (c : Fin n → Aux) :
      ¬terminalTrial B T K v t b x c := by
    intro m
    exact h (m.1.symm ▸ filter_subset _ _)
  simp only [renewCount,Masks.ind,if_neg (empty _ _ _),sum_const_zero,avg,zero_div]

def endPayment (T K : Finset (Fin n)) (c : Fin n → Credit) (E : ℕ → ℕ → ℚ) :=
  if K⊆T then (∏ i,(c i).fee (decide (i∈T)))*E K.card (T.card-K.card) else 0

theorem clear (h : B≤44) {c : Fin n → Credit} {E : ℕ → ℕ → ℚ}
    (m : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (d : ∀ i,Credit.holds (goal B t) 36 (S i) (c i))
    (key : ∀ i,i∈K ↔ (c i).hot=true)
    (small : ∀ i∉T,c i=.fresh → ((S i).card:ℚ)≤2^46) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ endPayment T K c E := by
  unfold endPayment
  split
  · rename_i j
    apply paidUsing h j _ (fun i => Credit.low (d i) _) _ m pos
    · intro i
      have eq : (orient T K i).live=(c i.val).hot := by
        rw [orient];split
        · exact ((key _).mp (by assumption)).symm
        rename_i l
        exact (Bool.eq_false_iff.mpr (mt (key _).mpr l)).symm
      have plain : orient T K i=.pending ∨ orient T K i=.centered := by
        rw [orient];split <;> simp
      rw [decide_eq_true i.property]
      apply Credit.deliver (Credit.shrink (d i.val) (filter_subset _ _)) _ plain _ eq
      intro x p
      exact (mem_filter.mp p).2.trans ((key _).trans (iff_of_eq (congrArg (·=true) eq.symm)))
    intro i ni
    rw [decide_eq_false ni]
    exact Credit.unused (d i) (small i ni)
  rename_i j
  simp [zeroIfMissing j,avg]
#print axioms clear
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

