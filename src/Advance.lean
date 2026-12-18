import BlockCost
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def sameAt (v x : Path) := v.1.val%16 = x.1.val%16

def beforeMark (v x : Path) (prev : Option ℕ) (m j : ℕ) : Prop :=
  match prev with
  | none => m=j ∧ (∀ i, i < m → ¬touch (edge v i) (edge x i))
  | some n => m=n+1+j ∧ touch (edge v n) (edge x n) ∧
      (∀ i, n < i → i < m → ¬touch (edge v i) (edge x i))

def prepaid (v x : Path) : Option ℕ → ℚ
  | none => 1
  | some n => boost v x n

def gapPrice (s : ℕ) : Option ℕ → ℚ
  | none => dormant s / 1024
  | some n => ordinaryPrice (stage n) s / 1024

def localCost (v x : Path) (prev : Option ℕ) (m : ℕ) : ℚ :=
  if (edge v m).1=(edge x m).1 then 1/2 else gapPrice (stage m) prev

def fresh (v x : Path) (prev : Option ℕ) := prev=none ∧ ¬sameAt v x

theorem sameZero (v x : Path) : (edge v 0).1=(edge x 0).1 ↔ sameAt v x := by
  rw [Fin.ext_iff,edge,edge]
  change Joint.read v 0 %2049=Joint.read x 0%2049 ↔ _
  rw [originRead,originRead,sameAt]
  omega

theorem firstParent (v x : Path) (m : ℕ) (hm : m<44)
    (quiet : ∀ i, i < m → ¬touch (edge v i) (edge x i))
    (same : (edge v m).1=(edge x m).1) : m=0 := by
  cases m with
  | zero => rfl
  | succ m => exact (quiet m (by omega) (.inr (.inl ((equalParent _ _ _ hm.le).mp same)))).elim

theorem advanced (v x : Path) (prev : Option ℕ) (m j : ℕ) (hm : m<44)
    (h : beforeMark v x prev m j) (c : touch (edge v m) (edge x m)) :
    (if fresh v x prev then (Mark.mk j (edge v m).1 (edge v m).2).firstRate
      else (Mark.mk j (edge v m).1 (edge v m).2).rate) ≤ prepaid v x prev * localCost v x prev m := by
  cases prev with
  | none =>
    obtain ⟨e0,q⟩ := h; subst j
    rw [prepaid,one_mul,localCost]
    by_cases s : sameAt v x
    · have e := (sameZero v x).mpr s
      have em : m=0 := by
        by_contra ne
        exact q 0 (by omega) (.inl e)
      subst m
      rw [if_neg (fun u => u.2 s),if_pos e]
      norm_num [Mark.rate,Mark.cap,Mark.L]
    · have u := containsStage m hm
      have k : (edge v m).1≠(edge x m).1 := by
        intro eq
        have z := firstParent v x m hm q eq
        subst m
        exact s ((sameZero v x).mp eq)
      rw [if_pos ⟨rfl,s⟩,if_neg k,gapPrice]
      exact firstTrigger v x _ _ u.1 u.2 s c
  | some n =>
    obtain ⟨rfl,p,q⟩ := h
    rw [if_neg (fun u => by cases u.1),prepaid,localCost]
    split
    · rename_i eq
      have z := sharedLast v x n j hm q eq
      subst j
      apply le_trans _ (mul_le_mul_of_nonneg_right (boostNN v x n) (by norm_num : (0:ℚ)≤1/2))
      norm_num [Mark.rate,Mark.cap,Mark.L]
    · exact reactivate v x n j hm p q ⟨by assumption,c⟩

theorem noMark (v x : Path) (prev : Option ℕ) (m j : ℕ)
    (h : beforeMark v x prev m j) (e : ¬touch (edge v m) (edge x m)) :
    beforeMark v x prev (m+1) (j+1) := by
  cases prev with
  | none =>
    obtain ⟨p,q⟩ := h
    refine ⟨by omega,fun i hi => ?_⟩
    by_cases b : i=m
    · rwa [b]
    exact q i (by omega)
  | some n =>
    obtain ⟨p,c,q⟩ := h
    refine ⟨by omega,c,fun i hi hu => ?_⟩
    by_cases b : i=m
    · rwa [b]
    exact q i hi (by omega)

#print axioms advanced
end
end Short2755.Primary.Trio.Track
