import Alias29Geometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 50000
set_option maxHeartbeats 95000000
def ones : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2+ones n (x/2)
def bits (z : Int) := ones 12 z.toNat
def L (h i : Nat) (x : Int) := max 0 ((2*x-1)*size (h-i-1))
def R (h i : Nat) (x : Int) := min (size h) ((2*x+1)*size (h-i-1))
def mid (h i : Nat) (x : Int) := 2*x*size (h-i-1)
def bcheck (h i : Nat) (x : Int) :=
  let l := L h i x
  let r := R h i x
  let n := size h
  let m := mid h i x
  (l < m → i+1 ≤ bits l + bits (n-m)) ∧
  (m < r → i+1 ≤ bits m + bits (n-r)) ∧
  ∀ d  <  (r-l).toNat, let z := l+d
    bits r ≤ bits z+1 ∧ bits (n-l) ≤ bits (n-(z+1))+1 ∧
    bits m ≤ bits z ∧ bits (n-m) ≤ bits (n-(z+1)) ∧
    (z < m → bits l ≤ bits z) ∧ (m < z+1 → bits (n-r) ≤ bits (n-(z+1)))
instance (h i : Nat) (x : Int) : Decidable (bcheck h i x) := by unfold bcheck;dsimp only;infer_instance

/-- Adding an offset below the alignment cannot clear a set bit in the
aligned prefix. This also holds when only the low n bits are counted. -/
private theorem ones_min (p n a d : Nat) (hd : d < 2^p) :
    ones n (2^p * a) ≤ ones n (2^p * a + d) := by
  induction p generalizing n d with
  | zero =>
    change d < 1 at hd
    have hz : d = 0 := by omega
    subst d
    exact Nat.le_refl _
  | succ p ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      rw [Nat.pow_succ] at hd ⊢
      rw [Nat.mul_comm (2^p) 2, Nat.mul_assoc]
      let v := 2^p * a
      change ones (n+1) (2*v) ≤ ones (n+1) (2*v + d)
      have step : ones n v ≤ ones n (v + d/2) := ih n (d/2) (by omega)
      have left : 2*v / 2 = v := by omega
      have right : (2*v + d) / 2 = v + d/2 := by omega
      simp only [ones, left, right]
      omega

private def alignedBlock (p : Nat) (a b : Int) : Prop :=
  0 ≤ a ∧ a.toNat % 2^p = 0 ∧ (b-a).toNat ≤ 2^p

private theorem bits_min {p : Nat} {a b z : Int}
    (h : alignedBlock p a b) (lo : a ≤ z) (hi : z < b) : bits a ≤ bits z := by
  obtain ⟨ha, halign, hlen⟩ := h
  have eq := Nat.mod_add_div a.toNat (2^p)
  rw [halign, Nat.zero_add] at eq
  have step := ones_min p 12 (a.toNat / 2^p) (z.toNat - a.toNat) (by omega)
  rw [eq, show a.toNat + (z.toNat - a.toNat) = z.toNat by omega] at step
  exact step

/-- On each nonempty half [a,b), the two minima occur at a and at n-b
in the reflected interval. Check only these endpoints and the alignment. -/
private def endpoints (p i : Nat) (n l m r : Int) : Prop :=
  (l < m →
    i+1 ≤ bits l + bits (n-m) ∧ alignedBlock p l m ∧ alignedBlock p (n-m) (n-l) ∧
    bits r ≤ bits l + 1 ∧ bits (n-l) ≤ bits (n-m) + 1 ∧ bits m ≤ bits l) ∧
  (m < r →
    i+1 ≤ bits m + bits (n-r) ∧ alignedBlock p m r ∧ alignedBlock p (n-r) (n-m) ∧
    bits r ≤ bits m + 1 ∧ bits (n-l) ≤ bits (n-r) + 1 ∧ bits (n-m) ≤ bits (n-r))

private instance endpointsDecidable (p i : Nat) (n l m r : Int) : Decidable (endpoints p i n l m r) := by
  unfold endpoints alignedBlock
  infer_instance

private theorem coverInterior {p i : Nat} {n l m r : Int} (h : endpoints p i n l m r)
    (z : Int) (lo : l ≤ z) (hi : z < r) :
    bits r ≤ bits z+1 ∧ bits (n-l) ≤ bits (n-(z+1))+1 ∧
    bits m ≤ bits z ∧ bits (n-m) ≤ bits (n-(z+1)) ∧
    (z < m → bits l ≤ bits z) ∧ (m < z+1 → bits (n-r) ≤ bits (n-(z+1))) := by
  by_cases hz : z < m
  · obtain ⟨_, f, g, hr, hl, hm⟩ := h.1 (by omega)
    have hx := bits_min f lo hz
    have hy := bits_min (z := n-(z+1)) g (by omega) (by omega)
    exact ⟨Nat.le_trans hr (Nat.add_le_add_right hx 1),
      Nat.le_trans hl (Nat.add_le_add_right hy 1), Nat.le_trans hm hx, hy,
      fun _ => hx, fun hbad => False.elim (by omega)⟩
  · have hmz : m ≤ z := by omega
    obtain ⟨_, f, g, hr, hl, hm⟩ := h.2 (by omega)
    have hx := bits_min f hmz hi
    have hy := bits_min (z := n-(z+1)) g (by omega) (by omega)
    exact ⟨Nat.le_trans hr (Nat.add_le_add_right hx 1),
      Nat.le_trans hl (Nat.add_le_add_right hy 1), hx, Nat.le_trans hm hy,
      fun hbad => False.elim (hz hbad), fun _ => hy⟩

private abbrev edgeCheck (h i : Nat) (x : Int) :=
  endpoints (h-i-1) i (size h) (L h i x) (mid h i x) (R h i x)

private theorem edgeCheck_sound {h i : Nat} {x : Int} (c : edgeCheck h i x) :
    bcheck h i x := by
  unfold bcheck
  dsimp only
  refine ⟨fun hl => (c.1 hl).1, fun hr => (c.2 hr).1, ?_⟩
  intro d hd
  exact coverInterior c (L h i x + d) (by omega) (by omega)

private theorem checkedWidth (h : Nat)
    (c : ∀ i < h, ∀ x ≤ (2^i : Nat), edgeCheck h i x) :
    ∀ i < h, ∀ x ≤ (2^i : Nat), bcheck h i x :=
  fun i hi x hx => edgeCheck_sound (c i hi x hx)

private theorem checkedLevel (h i : Nat)
    (c : ∀ x ≤ (2^i : Nat), edgeCheck h i x) :
    ∀ x ≤ (2^i : Nat), bcheck h i x :=
  fun x hx => edgeCheck_sound (c x hx)

theorem h0 : ∀ i < 0, ∀ x≤(2^i : Nat), bcheck 0 i x :=
  checkedWidth 0 (by decide +kernel)
theorem h1 : ∀ i < 1, ∀ x≤(2^i : Nat), bcheck 1 i x :=
  checkedWidth 1 (by decide +kernel)
theorem h2 : ∀ i < 2, ∀ x≤(2^i : Nat), bcheck 2 i x :=
  checkedWidth 2 (by decide +kernel)
theorem h3 : ∀ i < 3, ∀ x≤(2^i : Nat), bcheck 3 i x :=
  checkedWidth 3 (by decide +kernel)
theorem h4 : ∀ i < 4, ∀ x≤(2^i : Nat), bcheck 4 i x :=
  checkedWidth 4 (by decide +kernel)
theorem h5 : ∀ i < 5, ∀ x≤(2^i : Nat), bcheck 5 i x :=
  checkedWidth 5 (by decide +kernel)
theorem h6 : ∀ i < 6, ∀ x≤(2^i : Nat), bcheck 6 i x :=
  checkedWidth 6 (by decide +kernel)
theorem h7 : ∀ i < 7, ∀ x≤(2^i : Nat), bcheck 7 i x :=
  checkedWidth 7 (by decide +kernel)
theorem h8 : ∀ i < 8, ∀ x≤(2^i : Nat), bcheck 8 i x :=
  checkedWidth 8 (by decide +kernel)
theorem h9i0 : ∀ x≤(2^0 : Nat), bcheck 9 0 x :=
  checkedLevel 9 0 (by decide +kernel)
theorem h9i1 : ∀ x≤(2^1 : Nat), bcheck 9 1 x :=
  checkedLevel 9 1 (by decide +kernel)
theorem h9i2 : ∀ x≤(2^2 : Nat), bcheck 9 2 x :=
  checkedLevel 9 2 (by decide +kernel)
theorem h9i3 : ∀ x≤(2^3 : Nat), bcheck 9 3 x :=
  checkedLevel 9 3 (by decide +kernel)
theorem h9i4 : ∀ x≤(2^4 : Nat), bcheck 9 4 x :=
  checkedLevel 9 4 (by decide +kernel)
theorem h9i5 : ∀ x≤(2^5 : Nat), bcheck 9 5 x :=
  checkedLevel 9 5 (by decide +kernel)
theorem h9i6 : ∀ x≤(2^6 : Nat), bcheck 9 6 x :=
  checkedLevel 9 6 (by decide +kernel)
theorem h9i7 : ∀ x≤(2^7 : Nat), bcheck 9 7 x :=
  checkedLevel 9 7 (by decide +kernel)
theorem h9i8 : ∀ x≤(2^8 : Nat), bcheck 9 8 x :=
  checkedLevel 9 8 (by decide +kernel)
theorem h9 : ∀ i < 9, ∀ x≤(2^i : Nat), bcheck 9 i x := by
  intro i hi
  by_cases e : i=0
  · subst i;exact h9i0
  by_cases e : i=1
  · subst i;exact h9i1
  by_cases e : i=2
  · subst i;exact h9i2
  by_cases e : i=3
  · subst i;exact h9i3
  by_cases e : i=4
  · subst i;exact h9i4
  by_cases e : i=5
  · subst i;exact h9i5
  by_cases e : i=6
  · subst i;exact h9i6
  by_cases e : i=7
  · subst i;exact h9i7
  by_cases e : i=8
  · subst i;exact h9i8
  omega
theorem h10i0 : ∀ x≤(2^0 : Nat), bcheck 10 0 x :=
  checkedLevel 10 0 (by decide +kernel)
theorem h10i1 : ∀ x≤(2^1 : Nat), bcheck 10 1 x :=
  checkedLevel 10 1 (by decide +kernel)
theorem h10i2 : ∀ x≤(2^2 : Nat), bcheck 10 2 x :=
  checkedLevel 10 2 (by decide +kernel)
theorem h10i3 : ∀ x≤(2^3 : Nat), bcheck 10 3 x :=
  checkedLevel 10 3 (by decide +kernel)
theorem h10i4 : ∀ x≤(2^4 : Nat), bcheck 10 4 x :=
  checkedLevel 10 4 (by decide +kernel)
theorem h10i5 : ∀ x≤(2^5 : Nat), bcheck 10 5 x :=
  checkedLevel 10 5 (by decide +kernel)
theorem h10i6 : ∀ x≤(2^6 : Nat), bcheck 10 6 x :=
  checkedLevel 10 6 (by decide +kernel)
theorem h10i7 : ∀ x≤(2^7 : Nat), bcheck 10 7 x :=
  checkedLevel 10 7 (by decide +kernel)
theorem h10i8 : ∀ x≤(2^8 : Nat), bcheck 10 8 x :=
  checkedLevel 10 8 (by decide +kernel)
theorem h10i9 : ∀ x≤(2^9 : Nat), bcheck 10 9 x :=
  checkedLevel 10 9 (by decide +kernel)
theorem h10 : ∀ i < 10, ∀ x≤(2^i : Nat), bcheck 10 i x := by
  intro i hi
  by_cases e : i=0
  · subst i;exact h10i0
  by_cases e : i=1
  · subst i;exact h10i1
  by_cases e : i=2
  · subst i;exact h10i2
  by_cases e : i=3
  · subst i;exact h10i3
  by_cases e : i=4
  · subst i;exact h10i4
  by_cases e : i=5
  · subst i;exact h10i5
  by_cases e : i=6
  · subst i;exact h10i6
  by_cases e : i=7
  · subst i;exact h10i7
  by_cases e : i=8
  · subst i;exact h10i8
  by_cases e : i=9
  · subst i;exact h10i9
  omega
theorem h11i0 : ∀ x≤(2^0 : Nat), bcheck 11 0 x :=
  checkedLevel 11 0 (by decide +kernel)
theorem h11i1 : ∀ x≤(2^1 : Nat), bcheck 11 1 x :=
  checkedLevel 11 1 (by decide +kernel)
theorem h11i2 : ∀ x≤(2^2 : Nat), bcheck 11 2 x :=
  checkedLevel 11 2 (by decide +kernel)
theorem h11i3 : ∀ x≤(2^3 : Nat), bcheck 11 3 x :=
  checkedLevel 11 3 (by decide +kernel)
theorem h11i4 : ∀ x≤(2^4 : Nat), bcheck 11 4 x :=
  checkedLevel 11 4 (by decide +kernel)
theorem h11i5 : ∀ x≤(2^5 : Nat), bcheck 11 5 x :=
  checkedLevel 11 5 (by decide +kernel)
theorem h11i6 : ∀ x≤(2^6 : Nat), bcheck 11 6 x :=
  checkedLevel 11 6 (by decide +kernel)
theorem h11i7 : ∀ x≤(2^7 : Nat), bcheck 11 7 x :=
  checkedLevel 11 7 (by decide +kernel)
theorem h11i8 : ∀ x≤(2^8 : Nat), bcheck 11 8 x :=
  checkedLevel 11 8 (by decide +kernel)
theorem h11i9 : ∀ x≤(2^9 : Nat), bcheck 11 9 x :=
  checkedLevel 11 9 (by decide +kernel)
theorem h11i10 : ∀ x≤(2^10 : Nat), bcheck 11 10 x :=
  checkedLevel 11 10 (by decide +kernel)
theorem h11 : ∀ i < 11, ∀ x≤(2^i : Nat), bcheck 11 i x := by
  intro i hi
  by_cases e : i=0
  · subst i;exact h11i0
  by_cases e : i=1
  · subst i;exact h11i1
  by_cases e : i=2
  · subst i;exact h11i2
  by_cases e : i=3
  · subst i;exact h11i3
  by_cases e : i=4
  · subst i;exact h11i4
  by_cases e : i=5
  · subst i;exact h11i5
  by_cases e : i=6
  · subst i;exact h11i6
  by_cases e : i=7
  · subst i;exact h11i7
  by_cases e : i=8
  · subst i;exact h11i8
  by_cases e : i=9
  · subst i;exact h11i9
  by_cases e : i=10
  · subst i;exact h11i10
  omega
theorem bitsChecked : ∀ h≤11, ∀ i < h, ∀ x≤(2^i : Nat), bcheck h i x := by
  intro h hh
  by_cases e : h=0
  · subst h;exact h0
  by_cases e : h=1
  · subst h;exact h1
  by_cases e : h=2
  · subst h;exact h2
  by_cases e : h=3
  · subst h;exact h3
  by_cases e : h=4
  · subst h;exact h4
  by_cases e : h=5
  · subst h;exact h5
  by_cases e : h=6
  · subst h;exact h6
  by_cases e : h=7
  · subst h;exact h7
  by_cases e : h=8
  · subst h;exact h8
  by_cases e : h=9
  · subst h;exact h9
  by_cases e : h=10
  · subst h;exact h10
  by_cases e : h=11
  · subst h;exact h11
  omega
#print axioms bitsChecked
end Short2755.Primary.RootGame.Alias29.Reentry.Cover

-- Paired timing sample of twenty modules.
