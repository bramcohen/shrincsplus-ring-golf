import TrioBridgeTransfer
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def word (p : Path) := (wire p).val/67108864
variable {q : ℕ}
def valid (m : Fin q → ℕ) (n : ℕ) :=
    (∃ j, supplies (n/2048) (m j/2048)) ∧ (∃ j, close (n/2048) (m j/2048)) ∧
    (∃ j, supplies (n/64) (m j/64)) ∧ (∃ j, supplies n (m j)) ∧ (∃ j, close n (m j))
def candidates (m : Fin q → ℕ) := (range 4194304).filter (valid m)
variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
theorem earlySites (hi : layer i=0) :
    earlyKeys i B R ⊆ candidates (fun j => word (B j)) := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  have obs := hasSite i B R hi p (mem_filter.mp hp).1
  have t7 := obs 1 2 (by decide) (by decide)
  obtain ⟨j,t8⟩ := obs 2 0 (by decide) (by decide)
  have t12 := obs 3 0 (by decide) (by decide)
  have t18 := obs 5 0 (by decide) (by decide)
  obtain ⟨k,t19⟩ := obs 5 1 (by decide) (by decide)
  have a := successor _ _ t8
  have b := successor _ _ t19
  apply mem_filter.mpr
  constructor
  · apply mem_range.mpr
    have := (encode p).isLt
    omega
  unfold valid word
  simp only [prefixNum,Nat.div_div_eq_div_mul] at a b t7 t12 t18 ⊢
  exact ⟨t7,⟨j,a⟩,t12,t18,k,b⟩

variable (D : Finset (Fin (load i))) (Y : Helpers i)
def words (P F : Fin q → Path) (E : Finset (Fin q)) := fun j => word (mix E P F j)
theorem uniform (hi : layer i=0) :
    earlyMax i D B R Y ≤ (candidates (words B Y D)).card := by
  unfold earlyMax
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  apply card_le_card
  apply (earlySites _ _ _ hi).trans
  have small (v : Wire) (t : Suf) : (replace v t).val/67108864=v.val/67108864 := by
    have := t.isLt
    unfold replace
    simp only
    omega
  have eq : (fun j => word (mix D B (switch D (Middle.switch D Y x) y) j))=words B Y D := by
    funext j
    by_cases hj : j ∈ D
    · simp [words,mix,hj]
    simp only [word,words,mix,hj,if_false,switch,Middle.switch,switchWire,Middle.switchWire,small,Middle.old]
  rw [eq]

abbrev Draw := Fin 2048
def fromDigits (z : Draw × Draw) := z.1.val*2048+z.2.val
def wordEquiv : (Draw × Draw) × Fin 67108864 ≃ Wire where
  toFun z := ⟨fromDigits z.1*67108864+z.2.val,by
    have := z.1.1.isLt
    have := z.1.2.isLt
    have := z.2.isLt
    unfold fromDigits
    omega⟩
  invFun w := ((⟨w.val/137438953472,by have := w.isLt; omega⟩,⟨w.val/67108864%2048,by omega⟩),
    ⟨w.val%67108864,by omega⟩)
  left_inv z := by
    have := z.1.1.isLt
    have := z.1.2.isLt
    have := z.2.isLt
    simp only [fromDigits,Prod.mk.injEq,Fin.ext_iff]
    apply Prod.ext
    · apply Prod.ext <;> apply Fin.ext <;> simp only [fromDigits] <;> omega
    apply Fin.ext
    simp only [fromDigits]
    omega
  right_inv w := by
    apply Fin.ext
    simp only [fromDigits]
    omega

def assemble : (Draw × Draw) × (Fin 67108864 × Fin 4) ≃ Path :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr wordEquiv (Equiv.refl _)).trans unpack.symm)
theorem assembleWord (z : Draw × Draw) (a : Fin 67108864 × Fin 4) :
    word (assemble (z,a))=fromDigits z := by
  rw [word,←unpackFirst]
  change (unpack (unpack.symm (wordEquiv (z,a.1),a.2))).1.val / 67108864 = _
  rw [Equiv.apply_symm_apply]
  change (fromDigits z*67108864+a.1.val)/67108864=_
  have := a.1.isLt
  omega
def raw (D : Finset (Fin q)) (p : Fin q → ℕ) (z : Fin q → Draw × Draw) (j : Fin q) :=
    if j ∈ D then p j else fromDigits (z j)
def digitGoal (q : ℕ) := ∀ D : Finset (Fin q), D.card=4 → ∀ p : Fin q → ℕ, (∀ j, p j < 4194304) →
    umean (Fin q → Draw × Draw) (fun z => ((candidates (raw D p z)).card:ℚ)^2) ≤ capA q

theorem reduceDigits (hi : layer i=0) (h : digitGoal (load i)) : earlyGoal i := by
  intro E hE P _ S
  let Z := Fin (load i) → Draw × Draw
  let A := Fin (load i) → Fin 67108864 × Fin 4
  let e : Z × A ≃ Helpers i := (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) assemble)
  have small (j) : word (P j)<4194304 := by
    have := (wire (P j)).isLt
    unfold word
    omega
  rw [←umean_equiv e,umean_prod]
  apply le_trans _ (h E hE (fun j => word (P j)) small)
  apply umean_mono
  intro z
  apply le_trans _ (umean_const A _).le
  apply umean_mono
  intro a
  have eq : words P (e (z,a)) E = raw E (fun j => word (P j)) z := by
    funext j
    change word (if j ∈ E then P j else assemble (z j,a j))=_
    by_cases hj : j ∈ E <;> simp [raw,hj,assembleWord]
  rw [←eq]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (uniform i P S E (e (z,a)) hi)) 2
#print axioms reduceDigits
end Early
end Window
end
end Short2755.Primary.TrioCross
