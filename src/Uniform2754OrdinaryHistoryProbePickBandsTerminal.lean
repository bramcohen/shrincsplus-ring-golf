import Uniform2754OrdinaryHistoryProbePickBandsCounted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def movePrice (u k n : ℕ) (b : Fin 11) (a : ℕ) (s : Counts) (next : ℕ → Counts → ℚ) :=
  counted u b ∅ k s.lit s.two s.three (n-s.size)
    (fun j m t => next (max a m) (s.advance j m t))

def total (u k n : ℕ) (E : ℕ → Counts → ℚ) : ℕ → ℕ → Counts → ℚ
  | 0 => fun a s => max 0 (E a s)
  | p+1 => fun a s => max 0 (movePrice u k n ⟨7-(p+1),by omega⟩ a s (total u k n E p))

def initial (u k n : ℕ) (E : ℕ → Counts → ℚ) (i : ℕ) :=
  if i=0 then 0 else total u k n E 7 0 ⟨i,0,0,0⟩

theorem totalNN (u k n : ℕ) (E : ℕ → Counts → ℚ) (p a : ℕ) (s : Counts) :
    0 ≤ total u k n E p a s := by
  cases p <;> rw [total] <;> exact le_max_left ..

theorem rolled (hu : Width u) (b : Fin 11) (h : Well b.val g) (k a : ℕ)
    (next : ℕ → Counts → ℚ) (nn : ∀ i s,0 ≤ next i s) :
    roll g u k b ∅ (fun j m t => next (max a m) ((state b.val g).advance j m t)) ≤
      movePrice u k (Fintype.card H) b a (state b.val g) next := by
  have eq : Fintype.card H - (state b.val g).size = (old g b.val).card := by
    have := countTotal g b.val
    omega
  rw [movePrice,eq]
  exact countedBound hu b h ∅ k _ (fun _ _ _ => nn ..)

def Terminal (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (E : ℕ → Counts → ℚ) :=
  ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ E a (state 7 g)

theorem initialClaim (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band}
    {E : ℕ → Counts → ℚ} (cert : Terminal u k d C j E) :
    RootClaim u k d C j (initial u k (Fintype.card H) E) := by
  let n := Fintype.card H
  let value : Weight := fun b => total u k n E (7-b)
  refine rootClaim ⟨value,?_,?_,?_,?_⟩
  · simp [initial]
  · intro i hi _
    rw [initial,if_neg (by omega : i ≠ 0)]
  · intro a g h
    exact (cert a g h).trans (le_max_right ..)
  intro b hb a g h
  have step := rolled hu b h k a (total u k n E (7-(b.val+1)))
    (totalNN u k n E _)
  apply step.trans
  change movePrice u k n b a (state b.val g) (total u k n E (7-(b.val+1))) ≤
    total u k n E (7-b.val) a (state b.val g)
  conv_rhs => rw [show 7-b.val = 7-(b.val+1)+1 by omega,total]
  have eq : (⟨7-(7-(b.val+1)+1),by omega⟩ : Fin 11)=b := Fin.ext (by dsimp;omega)
  rw [eq]
  exact le_max_right ..


abbrev Deck := Fin 3 → ℕ → Fin 4 → ℕ → Counts → ℚ

def deckRate (E : Deck) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1) (initial (Event.width k) 26 (i.val+1) (E k (i.val+1) d))

theorem terminalBound (C : Costs) {j : Band} (direct : j.val < 3) (E : Deck)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      Terminal (Event.width k) 26 d (C k n d) j (E k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (deckRate E) := by
  refine directRateBound direct (fun k n d => initial (Event.width k) 26 n (E k n d)) ?_
  intro k n l hi d
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := initialClaim hu (cert k n l hi d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms terminalBound
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
