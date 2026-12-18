import Uniform2754ChainRepairPhysicalDispatch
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

def settle (N : ℕ) (c : Account) (on : Bool) :=
  if on then c.fee true else @ite ℚ (c=.ordinary .fresh) (Classical.propDecidable _) (N:ℚ) (c.fee false)

def settlement (S : Fin n → Finset Seed) (T K : Finset (Fin n)) (c : Fin n → Account) (E : ℕ → ℕ → ℚ) :=
  if K⊆T then (∏ i,settle (S i).card (c i) (decide (i∈T)))*E K.card (T.card-K.card) else 0

theorem cap (h : B≤44) {c : Fin n → Account} {E : ℕ → ℕ → ℚ}
    (m : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (d : ∀ i,∀ U ⊆ S i,valid (goal B t) 36 U (c i))
    (key : ∀ i,i∈K ↔ (c i).hot=true)
    :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ settlement S T K c E := by
  unfold settlement
  split
  · rename_i j
    have nn (i) : 0 ≤ settle (S i).card (c i) (decide (i∈T)) := by
      unfold settle
      split
      · exact low (d i _ (Subset.refl _)) true
      split
      · exact Nat.cast_nonneg _
      exact low (d i _ (Subset.refl _)) false
    apply paidUsing h j _ nn _ m pos
    · intro i
      have eq : (orient T K i).live=(c i.val).hot := by
        rw [orient];split
        · exact ((key _).mp (by assumption)).symm
        rename_i l
        exact (Bool.eq_false_iff.mpr (mt (key _).mpr l)).symm
      have plain : orient T K i=.pending ∨ orient T K i=.centered := by
        rw [orient];split <;> simp
      rw [decide_eq_true i.property,settle,if_pos rfl]
      apply deliver (d i.val _ (filter_subset _ _)) _ plain _ eq
      intro x p
      exact (mem_filter.mp p).2.trans ((key _).trans (iff_of_eq (congrArg (·=true) eq.symm)))
    intro i ni
    rw [decide_eq_false ni,settle,if_neg (by decide : ¬false=true)]
    split
    · exact le_rfl
    rename_i z
    exact unused (d i _ (Subset.refl _)) (fun e => False.elim (z e))
  rename_i j
  simp [zeroIfMissing j,avg]
def restrict (w : Contacts.Path) (s : ℕ) (U : Fin n → Finset Seed) (g : Fin n → List Act)
    (i : Fin n) := (U i).filter fun x => reads (play x) w s (g i)

theorem receipt {c : Fin n → Account} {E : ℕ → ℕ → ℚ}
    {Y : Fin n → Contacts.Path} {g : Fin n → List Act}
    (h : B≤44)
    (m : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (st : staged (goal B t) s c Y g)
    (key : ∀ i,i∈K ↔ live (Y i) (goal B t) 36=true) :
    let D := restrict (goal B t) s S g
    avg (fun R => renewCount B D T K (switchRanks T v R) t) ≤
      settlement D T K (fun i => process s (c i) (g i)) E := by
  dsimp only
  refine cap h m pos ?_ (fun i => by rw [(st i).2.2];exact key i)
  intro i
  exact execute (fun U su => initial i U (su.trans (filter_subset _ _))) (st i).1
    (fun x hx => (mem_filter.mp hx).2)

#print axioms receipt
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

