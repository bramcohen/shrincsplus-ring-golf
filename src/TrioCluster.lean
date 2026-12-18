import TrioTriple
import Binomial
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rare
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 14000
variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}

theorem tailFixed (rate : ℚ) (f : A → ℕ) (j k : ℕ)
    (cap : umean A (fun x => if f x = j then 1 else 0) ≤ rate) :
    umean (Fin q → A) (fun H => if k ≤ (hits f j H).card then 1 else 0) ≤
      q.choose k * (rate : ℚ)^k := by
  let sets := univ.powersetCard k (α:=Fin q)
  let g := fun (s : Finset (Fin q)) (H : Fin q → A) => ∏ i, Rare.factor f j s i (H i)
  have nn : ∀ s H, 0 ≤ g s H := fun s H => prod_nonneg fun i _ => by
    unfold Rare.factor
    split_ifs <;> norm_num
  have point (H : Fin q → A) :
      (if k ≤ (hits f j H).card then (1:ℚ) else 0) ≤ ∑ s ∈ sets, g s H := by
    split
    next h =>
      obtain ⟨s,hs,he⟩ := exists_subset_card_eq h
      have hmem : s ∈ sets := mem_powersetCard.mpr ⟨subset_univ _,he⟩
      apply le_trans _ (single_le_sum (fun s _ => nn s H) hmem)
      have one : g s H = 1 := by
        apply prod_eq_one
        intro i _
        by_cases hi : i ∈ s
        · simp [Rare.factor,hi,(mem_filter.mp (hs hi)).2]
        · simp [Rare.factor,hi]
      exact one.ge
    exact sum_nonneg fun s _ => nn s H
  apply (umean_mono point).trans
  rw [umean_sum]
  have card : sets.card = q.choose k := by simp [sets]
  rw [←card,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro s hs
  unfold g
  rw [independent]
  have he : s.card = k := (mem_powersetCard.mp hs).2
  have eq : (∏ i : Fin q, if i ∈ s then (rate : ℚ) else 1) = (rate : ℚ)^k := by
    rw [prod_ite]
    simp [he]
  rw [←eq]
  apply prod_le_prod
  · intro i _
    apply umean_nonneg
    intro x
    unfold Rare.factor
    split_ifs <;> norm_num
  intro i _
  change umean A (fun x => Rare.factor f j s i x) ≤ _
  by_cases hi : i ∈ s
  · simpa only [Rare.factor,hi,if_true] using cap
  · simp [Rare.factor,hi,umean_const]
open Rank
open Trio.Joint (wire)
omit [Nonempty A] in
theorem someEvent {J : Type} [Fintype J] (f : J → A → Prop) [d : ∀ j a, Decidable (f j a)] (x : ℚ)
    (h : ∀ j, umean A (fun a => if f j a then 1 else 0) ≤ x) :
    umean A (fun a => if ∃ j, f j a then 1 else 0) ≤ Fintype.card J * x := by
  let g (j : J) (a : A) := if f j a then (1:ℚ) else 0
  have nn (a : A) (j : J) (_ : j ∈ univ) : 0 ≤ g j a := by unfold g; split <;> norm_num
  have pt (a : A) : (if ∃ j, f j a then (1:ℚ) else 0) ≤ ∑ j, g j a := by
    split
    · next yes =>
        obtain ⟨j,hj⟩ := yes
        apply le_trans _ (single_le_sum (nn a) (mem_univ j))
        simp only [g,if_pos hj,le_refl]
    · exact sum_nonneg (nn a)
  apply (umean_mono pt).trans
  rw [umean_sum]
  apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
  simp

abbrev Six := Fin 6 → Triple
def inSix (g : Gaps) (js : Six) (v : Path) : ℕ :=
    if ∃ j, triple g (wire v) = js j then 1 else 0
abbrev many (g : Gaps) (js : Six) (B : Fin q → Path) :=
    12 ≤ (Rare.hits (inSix g js) 1 B).card
abbrev cluster (B : Fin q → Path) :=
    ∃ g : Gaps, validGap g ∧ ∃ js : Six, many g js B

theorem sixRate (g : Gaps) (hg : validGap g) (js : Six) :
    umean Path (fun v => if inSix g js v = 1 then 1 else 0) ≤ 6/2^33 := by
  have z := someEvent (fun j v => triple g (wire v) = js j) (1/2^33) (fun j => tripleAtom g hg (js j))
  rw [Fintype.card_fin] at z
  apply le_trans _ (z.trans (show ((6:ℕ):ℚ)*(1/2^33) ≤ 6/2^33 by norm_num))
  apply umean_mono
  intro v
  unfold inSix
  split <;> norm_num

def clusterRate (q : ℕ) : ℚ := 15^3 * ((2049^3)^6 * (q.choose 12 * (6/2^33:ℚ)^12))
theorem clusterProbability :
    umean (Fin q → Path) (fun B => if cluster B then 1 else 0) ≤ clusterRate q := by
  have one (g : Gaps) :
      umean (Fin q → Path) (fun B => if validGap g ∧ ∃ js : Six, many g js B then 1 else 0) ≤
      Fintype.card Six * (q.choose 12 * (6/2^33:ℚ)^12) := by
    by_cases hg : validGap g
    · simp only [hg,true_and]
      exact someEvent (fun js B => 12 ≤ (Rare.hits (inSix g js) 1 B).card) _ fun js =>
        tailFixed (6/2^33) (inSix g js) 1 12 (sixRate g hg js)
    simp only [hg,false_and,if_false,umean_const]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
  apply (someEvent (fun g B => validGap g ∧ ∃ js : Six, many g js B) _ one).trans
  simp only [clusterRate,Gaps,Six,Triple,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)
#print axioms clusterProbability
end
end Short2755.Primary.TrioCross
