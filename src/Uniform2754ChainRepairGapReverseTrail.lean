import Alias29CoverTrail

/-! Read a trail by its last tile. The threshold is the previous right
endpoint plus the gap. For the empty trail it is -1. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
variable {α : Type} {D : Band α} {g : ℤ}

inductive Prefix (D : Band α) (g : ℤ) : ℤ → ℤ → List α → Prop
  | start : Prefix D g (-1) 0 []
  | add {l r xs t} (p : Prefix D g l r xs)
      (h : D.reaches g r t) (e : l < D.left t) :
      Prefix D g (r+g) (D.right t) (xs ++ [t])

def Before (D : Band α) (g x b : ℤ) (xs : List α) :=
  ∃ l, l < x ∧ Prefix D g l b xs

theorem Prefix.nonneg {l r xs} (p : Prefix D g l r xs) : 0 ≤ r := by
  induction p with
  | start => exact le_rfl
  | add _ h _ ih => exact ih.trans h.2.2.le

theorem Prefix.finish {l r b xs ys} (p : Prefix D g l r xs)
    (t : D.Trail g b l r ys) : ∃ h, Prefix D g h b (xs ++ ys) := by
  induction t generalizing xs with
  | done => exact ⟨_,by simpa using p⟩
  | take u v _ ih => simpa using ih (.add p u v)

theorem Prefix.limit {l r xs} (p : Prefix D g l r xs) (h : 0 ≤ g) :
    l < r+g := by
  cases p with
  | start => omega
  | add _ u _ => have := u.2.2; omega

theorem Trail.before {b xs} (h : 0 ≤ g) (t : D.Trail g b (-1) 0 xs) :
    D.Before g (b+g) b xs := by
  obtain ⟨l,p⟩ := Prefix.start.finish t
  exact ⟨l,p.limit h,by simpa using p⟩

theorem Before.zero {x xs} (p : D.Before g x 0 xs) : -1 < x ∧ xs = [] := by
  obtain ⟨_,hl,q⟩ := p
  generalize e : (0 : ℤ) = r at q
  cases q with
  | start => exact ⟨hl,rfl⟩
  | add q u _ =>
    have := q.nonneg.trans_lt u.2.2
    omega

theorem Before.last {x b xs} (p : D.Before g x b xs) (hb : 0 < b) :
    ∃ t r ys, D.allowed t ∧ D.right t = b ∧ 0 ≤ r ∧ r < b ∧
      D.left t ≤ r+g ∧ r+g < x ∧ D.Before g (D.left t) r ys ∧ xs = ys ++ [t] := by
  obtain ⟨l,hl,q⟩ := p
  cases q with
  | start => omega
  | add q u v => exact ⟨_,_,_,u.1,rfl,q.nonneg,u.2.2,u.2.1,hl,⟨_,v,q⟩,rfl⟩

#print axioms Trail.before
#print axioms Before.last
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
