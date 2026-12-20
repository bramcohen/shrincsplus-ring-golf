import Uniform2754HighSourceOrderedEventOrdPinRelease
import Uniform2754HighSourceOrderedEventOrdPinMoments

/-! A root child can receive its own pin only through a root edge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P : Finset Pin} {E : Field}
  {m t : ℕ} {x c : Site}

abbrev arc (R : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
    (m t : ℕ) (x c : Site) : PinFlow Pin :=
  ⟨leg R P E (label R b P E m) t x c⟩

theorem arc_unit : (arc R b P E m t x c).coeff ∅ = 1 := by simp [leg]

def Avoids (p : Pin) (f : PinFlow Pin) := ∀ A, p ∈ A → f.coeff A = 0

theorem Avoids.mul {p : Pin} {f g : PinFlow Pin} (hf : Avoids p f) (hg : Avoids p g) :
    Avoids p (f*g) := by
  intro A hp
  rw [mul_coeff]
  refine sum_eq_zero fun B _ => ?_
  by_cases h : p ∈ B
  · rw [hf B h,zero_mul]
  · rw [hg _ (mem_sdiff.mpr ⟨hp,h⟩),mul_zero]

theorem avoids_arc {p : Pin} (h : ∀ s y z, (s+1,z) = p → t < s → z ∈ kids {y} →
    y ∉ R s → ¬ canonLeg (R s) P s y z)
    (h0 : (t+1,c) = p → ¬ canonLeg (R t) P t x c) :
    Avoids p (arc R b P E m t x c) := by
  induction m generalizing t x c with
  | zero =>
    intro A hp
    have ha : A ≠ ∅ := ne_empty_of_mem hp
    simp [leg,ha,label]
  | succ m ih =>
    intro A hp
    have ha : A ≠ ∅ := ne_empty_of_mem hp
    change leg _ _ _ _ _ _ _ _ = _
    rw [leg,if_neg ha]
    by_cases he : (t+1,c) = p
    · rw [if_pos ⟨he.symm ▸ hp,h0 he⟩]
    split
    · rfl
    simp only [label]
    split
    · rw [mul_zero]
    next hh =>
      have hc : c ∉ R (t+1) := fun h' => hh (Or.inr (Or.inl h'))
      have aux (d : Site) (hd : d ∈ kids {c}) :
          Avoids p (arc R b P E m (t+1) c d) :=
        ih (fun s y z hz hs => h s y z hz (by omega))
          (fun e => h _ c d e (by omega) hd hc)
      have hz : Avoids p (branch R P E (label R b P E m) (t+1) c) :=
        (aux _ (by rw [two_kids]; exact mem_insert_self _ _)).mul
          (aux _ (by rw [two_kids]; exact mem_insert_of_mem (mem_singleton_self _)))
      rw [← branch_coeff,hz _ (mem_erase.mpr ⟨Ne.symm he,hp⟩),mul_zero,mul_zero]

theorem avoids_past {p : Pin} (h : p.1 ≤ t) : Avoids p (arc R b P E m t x c) := by
  apply avoids_arc
  · intro s y z e hs
    subst p
    simp only at h
    omega
  · intro e
    subst p
    simp only at h
    omega

theorem avoids_root {s : ℕ} {z : Site} (hz : z ∈ kids (R s))
    (h0 : (t+1,c) = (s+1,z) → x ∉ R t) :
    Avoids (s+1,z) (arc R b P E m t x c) := by
  have bad (a : Site) (ha : a ∉ R s) : ¬ canonLeg (R s) P s a z := by
    intro hk
    obtain ⟨y,hy,i,hi⟩ := (mem_kids _ _).mp hz
    exact (hk.resolve_left ha).1 y ((mem_kids _ _).mpr ⟨y,mem_singleton_self _,i,hi⟩) hy
  apply avoids_arc
  · intro u y w he _ _ hy
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact bad y hy
  · intro he
    have hx := h0 he
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact bad x hx

#print axioms avoids_root
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
