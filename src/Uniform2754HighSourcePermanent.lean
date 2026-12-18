import Uniform2754HighSourceRatesJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
set_option maxHeartbeats 2600000

def perm (x y z : Weights) :=
  x.1 * (y.2.1 * z.2.2 + y.2.2 * z.2.1) +
  x.2.1 * (y.1 * z.2.2 + y.2.2 * z.1) +
  x.2.2 * (y.1 * z.2.1 + y.2.1 * z.1)

theorem perm_le {x y z a b c : Weights} (e : x ≤ a) (f : y ≤ b) (g : z ≤ c) :
    perm x y z ≤ perm a b c := by
  simp only [Prod.le_def] at e f g
  obtain ⟨_,_,_⟩ := e
  obtain ⟨_,_,_⟩ := f
  obtain ⟨_,_,_⟩ := g
  unfold perm
  gcongr

def top (f : Weights → ℕ) : List Weights → ℕ
  | [] => 0
  | x::xs => max (f x) (top f xs)

theorem top_least (f : Weights → ℕ) (xs : List Weights) (x : Weights) (h : x ∈ xs) :
    f x ≤ top f xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [top]
    rcases List.mem_cons.mp h with rfl|a
    · exact le_max_left _ _
    exact (ih a).trans (le_max_right _ _)

def slot (s : Shape) (lag i j k r : ℕ) : List Weights :=
  if r < i then window s (lag+4)
  else if r < i+j then window s (lag+8)
  else if r < i+j+k then window s (lag+12)
  else [(1,1,1)]

def scale (i j k : ℕ) :=
  let n := 3-(i+j+k)
  6 / (i.factorial*j.factorial*k.factorial*n.factorial) * 2048^n

def charge (s : Shape) (lag i j k : ℕ) :=
  let f := slot s lag i j k
  scale i j k * top (fun a => top (fun b => top (perm a b) (f 2)) (f 1)) (f 0)

def adm (s : Shape) (lag i j k r : ℕ) (x : Weights) :=
  if r < i+j+k then
    ∃ d p, (if r < i then lag+4 else if r < i+j then lag+8 else lag+12) ≤ d ∧ allowed s d p x
  else x=(1,1,1)

theorem cap {s : Shape} {lag i j k r : ℕ} {x : Weights} (a : adm s lag i j k r x) :
    ∃ v ∈ slot s lag i j k r, x ≤ v := by
  unfold adm at a
  unfold slot
  split at a
  · obtain ⟨d,p,h,e⟩ := a
    split
    next m => rw [if_pos m] at h;exact envelope h e
    next m =>
      rw [if_neg m] at h
      split
      next w => rw [if_pos w] at h;exact envelope h e
      next w => rw [if_neg w] at h;exact envelope h e
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact ⟨x,by simp [a],le_rfl⟩

theorem bound {s : Shape} {lag i j k : ℕ} {x y z : Weights} (a : adm s lag i j k 0 x)
    (b : adm s lag i j k 1 y) (c : adm s lag i j k 2 z) :
    scale i j k * perm x y z ≤ charge s lag i j k := by
  obtain ⟨u,hu,eu⟩ := cap a
  obtain ⟨v,hv,ev⟩ := cap b
  obtain ⟨w,hw,ew⟩ := cap c
  unfold charge
  refine Nat.mul_le_mul_left _ ?_
  exact (perm_le eu ev ew).trans ((top_least (perm u v) _ _ hw).trans
    ((top_least (fun b => top (perm u b) (slot s lag i j k 2)) _ _ hv).trans (top_least (fun a => top (fun b => top (perm a b) (slot s lag i j k 2)) (slot s lag i j k 1)) _ _ hu)))
#print axioms bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
