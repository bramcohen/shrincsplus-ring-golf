import Alias29ColumnTop
namespace Alias29.Shortage

open Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

theorem prefix_fill {J : Type} [DecidableEq J] {v : View J}
    {n : ℕ} {l xs us : List J} {r ys ws : List Top.Right}
    (e : Top.fill v n l r xs ys = .fallback us ws) :
    (∃ t, us ++ t = xs ++ l) ∧ (∃ t, ws ++ t = ys ++ r) := by
  induction n generalizing l r xs ys with
  | zero => simp [Top.fill] at e; obtain ⟨rfl,rfl⟩ := e;exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  | succ n ih =>
    rw [Top.fill.eq_def] at e
    split at e
    · contradiction
    rename_i a b c d m i1 i2 i3 i4 eq
    have em : n = i4 := Nat.succ.inj eq
    subst i4
    split at e <;> split at e
    all_goals
      first
      | cases e; exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
      | split at e
        · cases e
          first
          | exact ⟨⟨_,by rw [List.append_assoc];rfl⟩,⟨_,rfl⟩⟩
          | exact ⟨⟨_,rfl⟩,⟨_,by rw [List.append_assoc];rfl⟩⟩
        split at e
        · contradiction
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih e

#print axioms prefix_fill
end
end Alias29.Shortage

-- rss41004
