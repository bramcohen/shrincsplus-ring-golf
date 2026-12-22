import Uniform2754ChainRepairPhysicalAdmission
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

namespace Coins.Account.Opening
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n B s g : ℕ} {bs : List ℕ} {K T : Finset (Fin n)}
    {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {u : Archive n} {x : Fin n → Seed} {i : Fin n}

structure Entry (w : Contacts.Path) (D : Fin n → Finset Seed)
    (T K : Finset (Fin n)) (i : Fin n) (p : ℚ) : Prop where
  nonneg : 0 ≤ p
  idle : i ∉ T → ((D i).card : ℚ) ≤ p
  used : ∀ h : i ∈ T, ∃ W : Bool → ℚ,
    Flex.Input play w (selectedSeeds w D T K ⟨i,h⟩) (orient T K ⟨i,h⟩) W ∧
    W (!(orient T K ⟨i,h⟩).live) ≤ p

theorem Entry.ofTerminal {D : Fin n → Finset Seed} {w : Contacts.Path} {p : ℚ}
    (sub : K ⊆ T) (nn : 0 ≤ p)
    (idle : terminalLane T K i = .none → ((D i).card : ℚ) ≤ p)
    (used : ∀ U ⊆ D i, ∀ f : Status, f = .pending ∨ f = .centered →
      (f.live = true ↔ terminalLane T K i = .centered) →
      (∀ x ∈ U, (play x).site 36 = w.site 36 ↔ f.live = true) →
      terminalLane T K i ≠ .none → ∃ W, Flex.Input play w U f W ∧ W (!f.live) ≤ p) :
    Entry w D T K i p := by
  refine ⟨nn,fun h => idle ?_,fun hi => ?_⟩
  · simp [terminalLane,h,mt (@sub i) h]
  have liveIff : (orient T K ⟨i,hi⟩).live = true ↔ i ∈ K := by
    by_cases e : i ∈ K <;> simp [orient,e,Status.live]
  refine used (selectedSeeds w D T K ⟨i,hi⟩) (filter_subset _ _) (orient T K ⟨i,hi⟩) ?_ ?_ ?_ ?_
  · rw [orient]
    split <;> simp
  · rw [liveIff]
    by_cases e : i ∈ K <;> simp [terminalLane,hi,e]
  · intro x hx
    exact (mem_filter.mp hx).2.trans liveIff.symm
  by_cases e : i ∈ K <;> simp [terminalLane,hi,e]

def rate (u : Archive n) (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (i : Fin n) :=
  traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows

def lane (u : Archive n) (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (i : Fin n) :=
  backward g u.masks u.tracks (terminalLane T K) bs u.rows i

theorem ordinary (dates : calendar s bs) (yes : u.admits B t s g c bs T K x)
    (sub : K ⊆ T) (initial : ready (goal B t) s (S i) (c i)) :
    Entry (goal B t) (u.slice B t s g S c bs) T K i
      (reserve (S i).card (c i) s (lane u g bs T K i) * rate u g bs T K i) := by
  let D := u.slice B t s g S c bs
  let d := process s (c i) (u.orders g c bs i)
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have good := validSound (initial _ (Subset.refl _)) low
  have le : reserve (S i).card d 36 (terminalLane T K i) ≤
      reserve (S i).card (c i) s (lane u g bs T K i) * rate u g bs T K i :=
    telescope good dates yes.2.2 (yes.1 i).1
  have validD (U : Finset Seed) (su : U ⊆ D i) : valid (goal B t) 36 U d :=
    execute (fun V sv => initial V (sv.trans (su.trans (filter_subset _ _)))) (yes.1 i).1
      (fun a ha => (mem_filter.mp (su ha)).2) U (Subset.refl _)
  have key : i ∈ K ↔ d.hot = true := by
    unfold d
    rw [(yes.1 i).2.2]
    exact yes.2.1 i
  refine ⟨(solvent (endSound good _) _ _ _).trans le,?_,?_⟩
  · intro ni
    refine le_trans ?_ le
    simp only [terminalLane,mt (@sub i) ni,ni,if_false,reserve,if_true,settle,Bool.false_eq_true]
    split
    · exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    rename_i z
    exact unused (validD _ (Subset.refl _)) (fun e => False.elim (z e))
  intro hi
  have eq : (orient T K ⟨i,hi⟩).live = d.hot := by
    rw [orient]
    split
    · exact (key.mp (by assumption)).symm
    rename_i h
    exact (Bool.eq_false_iff.mpr (mt key.mpr h)).symm
  have plain : orient T K ⟨i,hi⟩ = .pending ∨ orient T K ⟨i,hi⟩ = .centered := by
    rw [orient]
    split <;> simp
  have sel : selectedSeeds (goal B t) D T K ⟨i,hi⟩ ⊆ D i := filter_subset _ _
  obtain ⟨W,hw,bound⟩ := discount (validD _ sel) _ plain
    (fun _ h => (mem_filter.mp h).2.trans (key.trans (iff_of_eq (congrArg (·=true) eq.symm)))) eq
  rw [atEnd _ _ _ _ _ hi] at le
  exact ⟨W,hw,bound.trans le⟩

theorem invoice (h : B ≤ 44) (P : Fin n → ℚ) {E : ℕ → ℕ → ℚ}
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (pay : K ⊆ T → ∀ i, Entry (goal B t) (u.slice B t s g S c bs) T K i
      (P i * rate u g bs T K i)) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      if K ⊆ T then (∏ i, P i) * (∏ i, rate u g bs T K i) * E K.card (T.card-K.card)
      else 0 := by
  split
  · rename_i sub
    rw [←prod_mul_distrib]
    exact paidUsing h sub _ (fun i => (pay sub i).nonneg) (fun i => (pay sub i).idle)
      tbl pos (fun i => (pay sub i.val).used i.property)
  rename_i bad
  simp [zeroIfMissing bad,avg]

#print axioms Entry.ofTerminal
#print axioms ordinary
#print axioms invoice
end Coins.Account.Opening
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
