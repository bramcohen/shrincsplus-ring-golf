import Uniform2754CompleteRelativeSite
import Uniform2754CompleteTranslatedEnd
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
  {z : Site} {t t' : Tape} {x x' : Fin n → Seed}

theorem idleReads (a w : Contacts.Path) (s : ℕ) (xs : List Act)
    (idle : ∀ u ∈ xs, u = .idle) : Account.reads a w s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons u us ih =>
    have e := idle u List.mem_cons_self
    subst u
    rw [Account.reads]
    exact ⟨trivial,ih _ fun v hv => idle v (List.mem_cons_of_mem _ hv)⟩

theorem trialTranslated (hs : s ≤ 36) (hB : B ≤ s) (T K : Finset (Fin n))
    (v : DrawRanks n) (u : Bonus n)
    (hw : Translated s z (goal B t) (goal B t'))
    (h : ∀ i ∈ T, Translated s z (play (x i)) (play (x' i))) :
    terminalTrial B T K v t u.1 x u.2 → terminalTrial B T K v t' u.1 x' u.2 :=
  endsTranslated (x:=shifts u x) (y:=shifts u x') (v:=refresh v u)
    (T:=T) (K:=K) hs (hw.target hs (by omega) (fstBits u.1))
    fun i hi => (h i hi).seed hs (fstBits (u.2 i))

theorem testRelative (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A : Finset (Fin n)) (sub : T ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (u : Bonus n) (t t' : Tape) (x x' : Fin n → Seed)
    (tail : ∀ i : Fin (46-s), t ⟨i.val,by omega⟩ = t' ⟨i.val,by omega⟩)
    (rel : ∀ i ∈ A, (key s (x i)).1 - (goal B t).site s =
      (key s (x' i)).1 - (goal B t').site s ∧ (key s (x i)).2 = (key s (x' i)).2) :
    test s B g T K v t u x = test s B g T K v t' u x' := by
  have hw := targetTranslated hs B tail
  have h (i) (hi : i ∈ A) := seedTranslated hs (B:=B) (t:=t) (t':=t') (x:=x i) (y:=x' i) (rel i hi)
  have e : (∀ i, Account.reads (play (x i)) (goal B t) s (g i)) ↔
      ∀ i, Account.reads (play (x' i)) (goal B t') s (g i) := by
    apply forall_congr'
    intro i
    by_cases hi : i ∈ A
    · exact ⟨(h i hi).reads hw le_rfl (prog i),(h i hi).reverse.reads hw.reverse le_rfl (prog i)⟩
    exact iff_of_true (idleReads _ _ _ _ (idle i hi)) (idleReads _ _ _ _ (idle i hi))
  have f : terminalTrial B T K v t u.1 x u.2 ↔ terminalTrial B T K v t' u.1 x' u.2 :=
    ⟨trialTranslated hs hB T K v u hw fun i hi => h i (sub hi),
      trialTranslated hs hB T K v u hw.reverse fun i hi => (h i (sub hi)).reverse⟩
  simp only [test,e,f]

#print axioms testRelative
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
