import Uniform2754RimArithmeticDefCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- For a side subtree, record nonemptiness, exposed left and right depths,
and the number of blocked interior sites. -/
structure Branch where
  used : Bool
  left : ℕ
  right : ℕ
  cost : ℕ

def join (p q : Branch) : Branch :=
  ⟨p.used || q.used, p.left + p.used.toNat, q.right + q.used.toNat,
    p.cost + q.cost + max p.right q.left⟩

/-- Signed inclusion-exclusion over one mandatory leaf per remaining subtree.
After the first two levels the leaf runs left then all right, in coordinates
oriented from the target toward the exterior. A length-zero suffix has no
exposed or interior sites. -/
def tree (r : ℕ) : ℕ → (Branch → ℤ) → ℤ
  | 0, g => g ⟨false,0,0,0⟩ - g ⟨true,min 1 r,0,r-1⟩
  | n+1, g => tree r n fun p => tree r n fun q => g (join p q)

/-- Work in inward-to-outward coordinates for the departing child. Restore
physical order on return. Both target directions are summed by slot. -/
def directedSlot (H : ℕ) (u : Cut) (turn : Bool) (g : Sym → Cut → ℕ → ℤ) : ℤ :=
  let v := if turn then u.swap else u
  tree (H-2) 2 fun p =>
    let out : Cut := (v.1-1,p.left)
    g (p.used,v.2 == 0,v.1 == 0) (if turn then out.swap else out)
      (p.cost + max p.right (v.2-1))

def slot (H : ℕ) (u : Cut) (g : Sym → Cut → ℕ → ℤ) : ℤ :=
  directedSlot H u false g + directedSlot H u true g

def runSlots : List ℕ → Cut → (Pattern → Cut → ℕ → ℤ) → ℤ
  | [], u, g => g [] u 0
  | H::hs, u, g => slot H u fun s v d => runSlots hs v fun p w e => g (s::p) w (d+e)

theorem tree_total (r n : ℕ) (g : Bool → ℤ) :
    tree r n (fun p => g p.used) = g false - g true := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [tree]
    have e (p : Branch) : tree r n (fun q => g (join p q).used) =
        g (p.used || false) - g (p.used || true) :=
      ih (fun x => g (p.used || x))
    simp only [e]
    rw [ih (fun x => g (x || false) - g (x || true))]
    simp

theorem tree_add (r n : ℕ) (g h : Branch → ℤ) :
    tree r n (fun x => g x + h x) = tree r n g + tree r n h := by
  induction n generalizing g h with
  | zero => simp only [tree]; ring
  | succ n ih =>
    simp only [tree, ih]

theorem tree_mul (r n : ℕ) (m : ℤ) (g : Branch → ℤ) :
    tree r n (fun x => m * g x) = m * tree r n g := by
  induction n generalizing g with
  | zero => simp only [tree, mul_sub]
  | succ n ih => simp only [tree, ih]

theorem slot_total (H : ℕ) (u : Cut) (g : Bool → ℤ) :
    slot H u (fun s _ _ => g s.1) = 2 * (g false - g true) := by
  unfold slot directedSlot
  simp only [tree_total, two_mul]

theorem slot_add (H : ℕ) (u : Cut) (g h : Sym → Cut → ℕ → ℤ) :
    slot H u (fun s v d => g s v d + h s v d) = slot H u g + slot H u h := by
  unfold slot directedSlot
  simp only [tree_add]
  ring

theorem slot_mul (H : ℕ) (u : Cut) (m : ℤ) (g : Sym → Cut → ℕ → ℤ) :
    slot H u (fun s v d => m * g s v d) = m * slot H u g := by
  unfold slot directedSlot
  simp only [tree_mul, mul_add]

theorem slot_zero (H : ℕ) (u : Cut) : slot H u (fun _ _ _ => 0) = 0 := by
  simpa using slot_total H u (fun _ => 0)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
