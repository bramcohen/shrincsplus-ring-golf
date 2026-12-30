import Uniform2752InteriorJ3Lanes
import Uniform2752InteriorBandSieveUpperRef

/-! InteriorLoadBound2752 section 4: exact batched ceilings and the lane maximum.
`ceil_batch`: with `C = A 2^s / Z` and `x Z ≤ 2^s`, the ceiling of `C x / 2^s`
is the ceiling of `A x / Z`. `pk_ceil`: one product, one addition, one shift
and one mask give these ceilings in every lane. `pk_max`: the borrow-free lane
maximum. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

theorem ceil_batch (A x Z s : Nat) (hZ : 0 < Z) (hx : x * Z ≤ 2 ^ s) :
    (x * (A * 2 ^ s / Z) + (2 ^ s - 1)) / 2 ^ s = ceildiv (A * x) Z := by
  unfold ceildiv
  generalize hP : 2 ^ s = P at hx ⊢
  have hP0 : 0 < P := by rw [← hP]; positivity
  generalize hC : A * P / Z = C
  have c1 : C * Z ≤ A * P := by rw [← hC]; exact Nat.div_mul_le_self _ _
  have c2 : A * P < C * Z + Z := by rw [← hC]; exact Nat.lt_div_mul_add hZ
  generalize hN : (A * x + Z - 1) / Z = N
  have n1 : A * x + Z - 1 < N * Z + Z := by rw [← hN]; exact Nat.lt_div_mul_add hZ
  have n2 : N * Z ≤ A * x + Z - 1 := by rw [← hN]; exact Nat.div_mul_le_self _ _
  have n3 : A * x ≤ N * Z := by omega
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred hP0]
    have h : x * C * Z ≤ P * N * Z := calc
      x * C * Z = x * (C * Z) := by ring
      _ ≤ x * (A * P) := Nat.mul_le_mul_left _ c1
      _ = (A * x) * P := by ring
      _ ≤ (N * Z) * P := Nat.mul_le_mul_right _ n3
      _ = P * N * Z := by ring
    have := Nat.le_of_mul_le_mul_right h hZ
    omega
  · rw [Nat.le_div_iff_mul_le hP0]
    rcases Nat.eq_zero_or_pos N with h0 | hN1
    · rw [h0]; omega
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hAx : N' * Z + 1 ≤ A * x := by
      have : (N' + 1) * Z = N' * Z + Z := by ring
      omega
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with e | e
      · rw [e] at hAx; simp at hAx
      · exact e
    have h1 : (N' * Z + 1) * P ≤ x * (A * P) := by
      calc (N' * Z + 1) * P ≤ (A * x) * P := Nat.mul_le_mul_right _ hAx
        _ = x * (A * P) := by ring
    have h2 : x * (A * P) < x * (C * Z + Z) := Nat.mul_lt_mul_of_pos_left c2 hx0
    have h3 : N' * P * Z < x * C * Z := by
      have e1 : (N' * Z + 1) * P = N' * P * Z + P := by ring
      have e2 : x * (C * Z + Z) = x * C * Z + x * Z := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right h3
    have e3 : (N' + 1) * P = N' * P + P := by ring
    omega

theorem getD_map0 (f : Nat → Nat) (xs : List Nat) (j : Nat) (hj : j < xs.length) :
    (xs.map f).getD j 0 = f (xs.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem getD_rep (n a j : Nat) (hj : j < n) : (List.replicate n a).getD j 0 = a := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_replicate]

theorem pk_rep_mul (W n a : Nat) : a * pk W (List.replicate n 1) = pk W (List.replicate n a) := by
  rw [mul_comm, pk_mul]; simp

theorem fits_rep (W n a : Nat) (h : a < 2 ^ W) : Fits W (List.replicate n a) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact h

theorem pk_affine (W C k : Nat) (xs : List Nat) :
    pk W xs * C + k * pk W (List.replicate xs.length 1) = pk W (xs.map fun x => x * C + k) := by
  rw [pk_mul, pk_rep_mul, pk_add W _ _ (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- The packed ceiling: lane by lane `((x C + 2^s - 1) >> s) mod 2^v`. -/
theorem pk_ceil (W s v C : Nat) (hW : 0 < W) (hsv : s + v ≤ W) (xs : List Nat)
    (hy : ∀ x ∈ xs, x * C + (2 ^ s - 1) < 2 ^ W) :
    ((pk W xs * C + (2 ^ s - 1) * pk W (List.replicate xs.length 1)) >>> s) &&&
        ((2 ^ v - 1) * pk W (List.replicate xs.length 1)) =
      pk W (xs.map fun x => ((x * C + (2 ^ s - 1)) >>> s) % 2 ^ v) := by
  rw [pk_affine, pk_rep_mul]
  set ys := xs.map fun x => x * C + (2 ^ s - 1)
  have fy : Fits W ys := by
    intro y hy'; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy'; exact hy x hx
  have hv : 2 ^ v - 1 < 2 ^ W := by
    have : 2 ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < 2 ^ v := by positivity
    omega
  have fm : Fits W (List.replicate xs.length (2 ^ v - 1)) := fits_rep W _ _ hv
  have fr : Fits W (xs.map fun x => ((x * C + (2 ^ s - 1)) >>> s) % 2 ^ v) := by
    intro z hz; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  apply eq_pk W hW _ fr
  · apply lt_of_le_of_lt Nat.and_le_right
    simpa using pk_lt W _ fm
  · intro j b hj hb
    simp only [List.length_map] at hj
    rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_pk W _ fm j b hb, getD_rep _ _ _ hj,
      Nat.testBit_two_pow_sub_one, getD_map0 _ _ _ hj, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hbv : b < v
    · rw [show s + (W * j + b) = W * j + (s + b) by ring, testBit_pk W ys fy j (s + b) (by omega),
        getD_map0 _ _ _ hj]
      simp [hbv, Bool.and_comm]
    · simp [hbv]

/-- The lane maximum of InteriorLoadBound2752 section 4. -/
def pmaxW (W n u v : Nat) : Nat :=
  let G := 2 ^ (W - 1) * pk W (List.replicate n 1)
  let w := ((G + u - v) &&& G) >>> (W - 1)
  let L := (w <<< W) - w
  (u &&& L) ||| (v &&& ((2 ^ (W * n) - 1) ^^^ L))

section Max
variable (W : Nat) (us vs : List Nat)

theorem zip_ext (f : Nat → Nat → Nat) (g : Nat → Nat → Nat) (op : Nat → Nat → Nat) :
    List.zipWith op (List.zipWith f us vs) (List.zipWith g us vs) =
      List.zipWith (fun a b => op (f a b) (g a b)) us vs := by
  apply List.ext_getElem (by simp)
  intro n _ _; simp

theorem zip_rep (f : Nat → Nat → Nat) (op : Nat → Nat → Nat) (c : Nat) (h : us.length = vs.length) :
    List.zipWith op (List.zipWith f us vs) (List.replicate us.length c) =
      List.zipWith (fun a b => op (f a b) c) us vs := by
  apply List.ext_getElem (by simp [h])
  intro n _ _; simp

theorem rep_zip (f : Nat → Nat → Nat) (op : Nat → Nat → Nat) (c : Nat) (h : us.length = vs.length) :
    List.zipWith op (List.replicate us.length c) (List.zipWith f us vs) =
      List.zipWith (fun a b => op c (f a b)) us vs := by
  apply List.ext_getElem (by simp [h])
  intro n _ _; simp

theorem zip_left (f : Nat → Nat → Nat) (op : Nat → Nat → Nat) (h : us.length = vs.length) :
    List.zipWith op us (List.zipWith f us vs) = List.zipWith (fun a b => op a (f a b)) us vs := by
  apply List.ext_getElem (by simp [h])
  intro n _ _; simp

theorem zip_right (f : Nat → Nat → Nat) (op : Nat → Nat → Nat) (h : us.length = vs.length) :
    List.zipWith op vs (List.zipWith f us vs) = List.zipWith (fun a b => op b (f a b)) us vs := by
  apply List.ext_getElem (by simp [h])
  intro n _ _; simp

theorem fits_zip (f : Nat → Nat → Nat)
    (hf : ∀ a ∈ us, ∀ b ∈ vs, f a b < 2 ^ W) : Fits W (List.zipWith f us vs) := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
  simp only [List.getElem_zipWith]
  exact hf _ (List.getElem_mem _) _ (List.getElem_mem _)

theorem pk_rep_all (W : Nat) : ∀ n, pk W (List.replicate n (2 ^ W - 1)) = 2 ^ (W * n) - 1 := by
  intro n
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [List.replicate_succ, pk, ih, Nat.mul_succ, pow_add]
    have h1 : 0 < 2 ^ W := by positivity
    have h2 : 0 < 2 ^ (W * n) := by positivity
    rw [Nat.mul_sub_one, mul_comm (2 ^ W) (2 ^ (W * n))]
    have : 2 ^ W ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_left _ h2
    omega

theorem testBit_top (W t : Nat) (hW : 0 < W) (ht : t < 2 ^ W) :
    t.testBit (W - 1) = decide (2 ^ (W - 1) ≤ t) := by
  have e : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq : t / 2 ^ (W - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have := Nat.testBit_div_two_pow (n := W - 1) t 0
  rw [Nat.zero_add] at this
  rw [← this]
  by_cases h : 2 ^ (W - 1) ≤ t
  · have : t / 2 ^ (W - 1) = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ (W - 1) by positivity) (x := 1) (y := t)).mpr
        (by rw [Nat.one_mul]; exact h)
      omega
    rw [this]; simp [h]
  · have : t / 2 ^ (W - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp [h]

theorem pk_max (hW : 1 < W) (hl : us.length = vs.length) (hu : Fits (W - 1) us) (hv : Fits (W - 1) vs) :
    pmaxW W us.length (pk W us) (pk W vs) = pk W (List.zipWith max us vs) := by
  have hW0 : 0 < W := by omega
  have eW : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hu' : ∀ a ∈ us, a < 2 ^ (W - 1) := hu
  have hv' : ∀ b ∈ vs, b < 2 ^ (W - 1) := hv
  have hl' : vs.length = us.length := hl.symm
  have fu : Fits W us := fun a ha => by have := hu' a ha; omega
  have fv : Fits W vs := fun b hb => by have := hv' b hb; omega
  set c := 2 ^ (W - 1) with hc
  -- the difference lanes
  set ts := List.zipWith (fun a b => c + a - b) us vs with hts
  have ft : Fits W ts := fits_zip W us vs _ fun a ha b hb => by
    have := hu' a ha; have := hv' b hb; omega
  have eT : c * pk W (List.replicate us.length 1) + pk W us - pk W vs = pk W ts := by
    have e1 : pk W ts + pk W vs = c * pk W (List.replicate us.length 1) + pk W us := by
      rw [pk_add W _ _ (by simp [hts, hl]), pk_rep_mul, pk_add W _ _ (by simp)]
      congr 1
      apply List.ext_getElem (by simp [hts, hl])
      intro j h1 h2
      simp only [hts, List.getElem_zipWith, List.getElem_replicate]
      have := hv' _ (List.getElem_mem (l := vs) (n := j) (by simp [hts] at h1; omega))
      omega
    omega
  -- the comparison bits
  set bs := List.zipWith (fun a b => if b ≤ a then 1 else 0) us vs with hbs
  have eA : pk W ts &&& c * pk W (List.replicate us.length 1) = pk W bs * c := by
    rw [pk_rep_mul, pk_bitwise W hW0 (· && ·) rfl (· &&& ·) Nat.testBit_land _ _ (by simp [hts, hl]) ft
      (fits_rep W us.length c (by have : 0 < c := (by positivity); omega)) ?fz, pk_mul]
    case fz =>
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      simp only [List.getElem_zipWith]
      exact lt_of_le_of_lt Nat.and_le_left (ft _ (List.getElem_mem _))
    congr 1
    apply List.ext_getElem (by simp [hts, hbs, hl])
    intro j h1 h2
    simp only [hts, hbs, List.getElem_zipWith, List.getElem_replicate, List.getElem_map]
    have hju : j < us.length := by simp [hts] at h1; omega
    have hjv : j < vs.length := by simp [hts] at h1; omega
    have ha := hu' _ (List.getElem_mem hju)
    have hb := hv' _ (List.getElem_mem hjv)
    have hc2 : c = 2 ^ (W - 1) := hc
    generalize us[j]'hju = a at ha ⊢
    generalize vs[j]'hjv = b at hb ⊢
    rw [Nat.and_two_pow, testBit_top W _ hW0 (by omega)]
    by_cases h : b ≤ a
    · have : 2 ^ (W - 1) ≤ c + a - b := by omega
      rw [decide_eq_true this, if_pos h]; simp [hc2]
    · have : ¬ 2 ^ (W - 1) ≤ c + a - b := by omega
      rw [decide_eq_false this, if_neg h]; simp
  have fb : Fits W bs := fits_zip W us vs _ fun a _ b _ => by
    have : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
    split_ifs <;> omega
  have ew : (pk W bs * c) >>> (W - 1) = pk W bs := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]
  set M := 2 ^ W - 1
  have eL : (pk W bs <<< W) - pk W bs = pk W (bs.map (· * M)) := by
    rw [Nat.shiftLeft_eq, ← pk_mul, Nat.mul_sub_one]
  have fbm : Fits W (bs.map (· * M)) := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [hbs, List.getElem_zipWith]
    have : 0 < 2 ^ W := by positivity
    split_ifs <;> simp only [M, Nat.one_mul, Nat.zero_mul] <;> omega
  unfold pmaxW
  simp only
  rw [eT, eA, ew, eL, ← pk_rep_all W us.length]
  have fM : Fits W (List.replicate us.length M) := fits_rep W us.length M (by have : 0 < 2 ^ W := (by positivity); omega)
  have fand : ∀ (xs ys : List Nat), Fits W xs → Fits W (List.zipWith (· &&& ·) xs ys) := by
    intro xs ys hx z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    simp only [List.getElem_zipWith]
    exact lt_of_le_of_lt Nat.and_le_left (hx _ (List.getElem_mem _))
  have fxor : Fits W (List.zipWith (· ^^^ ·) (List.replicate us.length M) (bs.map (· * M))) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    simp only [List.getElem_zipWith, List.getElem_replicate]
    exact Nat.xor_lt_two_pow (fM _ (List.mem_replicate.mpr ⟨by simp at hj; omega, rfl⟩)) (fbm _ (List.getElem_mem _))
  rw [pk_bitwise W hW0 (· ^^ ·) rfl (· ^^^ ·) Nat.testBit_xor _ _ (by simp [hbs, hl]) fM fbm fxor,
    pk_bitwise W hW0 (· && ·) rfl (· &&& ·) Nat.testBit_land _ _ (by simp [hbs, hl]) fu fbm (fand _ _ fu),
    pk_bitwise W hW0 (· && ·) rfl (· &&& ·) Nat.testBit_land _ _ (by simp [hbs, hl]) fv fxor (fand _ _ fv)]
  rw [pk_bitwise W hW0 (· || ·) rfl (· ||| ·) Nat.testBit_lor _ _ (by simp [hbs, hl]) (fand _ _ fu)
    (fand _ _ fv) ?fo]
  case fo =>
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    simp only [List.getElem_zipWith]
    exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left (fu _ (List.getElem_mem _)))
      (lt_of_le_of_lt Nat.and_le_left (fv _ (List.getElem_mem _)))
  congr 1
  apply List.ext_getElem (by simp [hbs, hl])
  intro j h1 h2
  simp only [hbs, List.getElem_zipWith, List.getElem_replicate, List.getElem_map]
  have ha := fu _ (List.getElem_mem (l := us) (n := j) (by simp [hbs] at h1; omega))
  have hb := fv _ (List.getElem_mem (l := vs) (n := j) (by simp [hbs] at h1; omega))
  split_ifs with h
  · simp only [Nat.one_mul, Nat.xor_self, Nat.and_zero, Nat.or_zero, M,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    omega
  · simp only [Nat.zero_mul, Nat.xor_zero, Nat.and_zero, Nat.zero_or, M,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    omega

end Max

end Uniform2752InteriorJ3
