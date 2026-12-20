import Uniform2754IncompleteRoleChord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Uniform2754.IncompleteRows (Row Roots lowerNode upperNode)
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
variable {k : Fin 3} {s : Finset (Fin n)} {d : DrawRanks n} {e : Shape n}

theorem privateGuard (ok : satisfied 44 s d e) (i : s) :
    ∃ a : Fin 4, witness 44 d e i.val (.last a) ∧
      ∀ j ∈ s, witness 44 d e j (.last a) → j = i.val := by
  obtain ⟨q,req,hit,unique⟩ := ok.2 i.val i.property
  cases q with
  | last a => exact ⟨a,hit,unique⟩
  | later t ys => obtain ⟨lo,hi,_⟩ := req; omega
  | early | cover => exact False.elim req

theorem guardSize (ok : satisfied 44 s d e) : s.card ≤ 4 := by
  choose a ha using privateGuard ok
  have inj : Function.Injective a := by
    intro i j eq
    apply Subtype.ext
    exact (ha j).2 i.val i.property (eq ▸ (ha i).1)
  simpa using Fintype.card_le_of_injective a inj

theorem noLargeAssignment (R : Roots) (k : Fin 3) (t : ℕ) (u : Finset (Fin n))
    (large : 4 < s.card) : assigned R k 44 t u s = 0 := by
  apply Subtype.ext
  change (∑ e ∈ inventory 44 s, roleWeight R k 44 t u s e) = 0
  apply sum_eq_zero
  intro e _
  have no (d : DrawRanks n) : ¬earliest k 44 s d e :=
    fun h => (not_le.mpr large) (guardSize (fromShape (by decide) h))
  simp only [roleWeight,selected44,probability,Masks.ind,if_neg (no _),avgConst,mul_zero]

/-- Only guard sets of size at most four need an endpoint comparison. -/
theorem guardFixed (A : Row t) (k : Fin 3) (n : ℕ)
    (small : ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u, s.card ≤ 4 →
      let r := u.card
      let x := assigned A.roots k 44 (t+11) u s
      let p := fun e => endpoint A 44 r e s.card
      let l := lowerNode r
      let b := upperNode r
      let w := 8*(r-1)-r*l
      let m := r*(b-l)
      if r = 0 then x ≤ p 4 else x^m ≤ p l^(m-w) * p b^w) :
    FixedSets A k n 44 := by
  intro u ne s hs
  by_cases h : s.card ≤ 4
  · exact small u ne s hs h
  dsimp only
  rw [noLargeAssignment _ _ _ _ (by omega : 4 < s.card)]
  split
  · positivity
  rename_i nz
  have pos : u.card * (upperNode u.card - lowerNode u.card) ≠ 0 := by
    apply Nat.mul_ne_zero nz
    unfold upperNode lowerNode
    split_ifs <;> omega
  rw [zero_pow pos]
  positivity

#print axioms guardFixed
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
