import Alias29SrSort
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrSortRun

/-! # Tree search: the merge loops of the sort in `ms_twins` -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Words, steps, arrays -/

theorem tn {x : Nat} (h : x ≤ MEMORY_BYTES) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h; omega)
theorem ok {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES) : Ok (BitVec.ofNat 64 x) := accessValid_of_align8 h8 h
theorem ad8 (x k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := bv_ofNat_add x k
theorem ne' {x y : Nat} (hx : x ≤ MEMORY_BYTES) (hy : y ≤ MEMORY_BYTES) (h : x ≠ y) : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
  rw [← tn hx, ← tn hy, e])

theorem Stp.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState} (h₁ : Stp image b n p c₁ s t) (h₂ : Stp image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : Stp image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

/-- The register `r` is not among those that changed. -/
theorem Stp.keep {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

theorem Arr.nil (s : MachineState) (a : Nat) : Arr s a [] := fun i h => absurd h (Nat.not_lt_zero i)
theorem arr_cons {s : MachineState} {a x : Nat} {l : List Nat} : Arr s a (x :: l) ↔ s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 x ∧ Arr s (a + 8) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rw [show a + 8 + 8 * i = a + 8 * (i + 1) by ring]; exact this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact h i (by simpa using hi)
theorem arr_append {s : MachineState} : ∀ {l r : List Nat} {a : Nat}, Arr s a (l ++ r) ↔ Arr s a l ∧ Arr s (a + 8 * l.length) r
  | [], r, a => by simp [Arr.nil]
  | x :: l, r, a => by
      rw [List.cons_append, arr_cons, arr_cons, arr_append, and_assoc, List.length_cons, show a + 8 + 8 * l.length = a + 8 * (l.length + 1) by ring]

theorem Arr.same {s t : MachineState} {a : Nat} {l : List Nat} (h : Arr s a l) (hm : ∀ a, t.getMem a = s.getMem a) : Arr t a l := fun i hi => (hm _).trans (h i hi)
/-- An array apart from the one changed range. -/
theorem Arr.out {s t : MachineState} {a x y : Nat} {l : List Nat} (h : Arr s a l) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ x ∨ y ≤ a) : Arr t a l := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- The `n` entries at `eb` have the keys `K`. -/
def Ks (s : MachineState) (eb n : Nat) (K : Nat → Nat) : Prop := ∀ j < n, keyAt s eb j = K j
theorem Ks.same {s t : MachineState} {eb n : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : ∀ a, t.getMem a = s.getMem a) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt; rw [hm, hm]
theorem Ks.out {s t : MachineState} {eb n x y : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : MemEqOutside [(x, y)] s t) (hb : eb + 24 * n ≤ MEMORY_BYTES)
    (hd : eb + 24 * n ≤ x ∨ y ≤ eb) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]

/-- Pointers to the entries `l`. -/
abbrev ptr (eb : Nat) (l : List Nat) : List Nat := l.map fun j => eb + 24 * j

theorem memOut {s t : MachineState} {r v : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) (hv : r + 8 ≤ v) :
    MemEqOutside [(r, v)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (r, v) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### `so_step` -/

/-- The comparison of two heads. -/
theorem cmpS (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 27) {eb n x y q e₂ : Nat} {K : Nat → Nat} (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ MEMORY_BYTES) (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ Stp image b k (if K x ≤ K y then 35 else 38) [.x17, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨s1, h1, m1⟩ := sS2 hc s hpc
  rw [r7, r16, tn (by omega), tn he, if_pos hq] at h1
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  obtain ⟨s2, h2, a17, a31, m2⟩ := sS3 hc s1 h1.pc (by rw [k29]; exact ok (by omega) (by omega)) (by rw [k30]; exact ok (by omega) (by omega))
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have kx := hK x hx
  have ky := hK y hy
  unfold keyAt at kx ky
  have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
  have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
  rw [k29, k30, m1, m1] at h2
  rw [k29, m1] at a17
  rw [k30, m1] at a31
  by_cases c1 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat
  · rw [if_pos c1] at h2
    refine ⟨s2, 4, by omega, ?_, m12⟩
    rw [if_pos (by omega)]
    exact h1.trans h2 [.x17, .x31]
  rw [if_neg c1] at h2
  obtain ⟨s3, h3, m3⟩ := sS4 hc s2 h2.pc
  rw [a17, a31] at h3
  by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
  · rw [if_pos c2] at h3
    have c2' := congrArg BitVec.toNat c2
    have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
    have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
    obtain ⟨s4, h4, m4⟩ := sS5 hc s3 h3.pc (by rw [j29, ad8]; exact ok (by omega) (by omega)) (by rw [j30, ad8]; exact ok (by omega) (by omega))
    rw [j29, j30, ad8, ad8, m3, m12, m3, m12] at h4
    refine ⟨s4, 8, by omega, ?_, fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
    have e : (if K x ≤ K y then 35 else 38) = if (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat then 38 else 35 := by
      split_ifs <;> omega
    rw [e]
    exact ((h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]).trans h4 [.x17, .x31]
  · rw [if_neg c2] at h3
    have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
    refine ⟨s3, 5, by omega, ?_, fun a => (m3 a).trans (m12 a)⟩
    rw [if_neg (by omega)]
    exact (h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]

/-- Registers of `so_step`. -/
abbrev clS : List Reg := [.x6, .x7, .x17, .x28, .x29, .x30, .x31]

/-- One entry from the left run to the output. -/
theorem putL (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 35) {p r z : Nat} (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) :
    ∃ t, Stp image b 5 (if r + 8 < z then 24 else 42) [.x6, .x28] s t ∧ t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  obtain ⟨s1, h1, a6, m1⟩ := sL hc s hpc (by rw [r28]; exact ok h8 (by omega))
  obtain ⟨s2, h2, a28, m2⟩ := sQ hc s1 h1.pc
  rw [h1.keep .x28, h1.keep .x13, r28, r13, ad8, tn (by omega), tn hz] at h2
  exact ⟨s2, h1.trans h2 _, by rw [h2.keep .x6, a6, r6, ad8], by rw [a28, h1.keep .x28, r28, ad8], fun a => by rw [m2, m1, r28]⟩

/-- One entry from the right run to the output. -/
theorem putR (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 38) {q r z : Nat} (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) :
    ∃ t, Stp image b 4 (if r + 8 < z then 24 else 42) [.x7, .x28] s t ∧ t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  obtain ⟨s1, h1, a7, a28, m1⟩ := sRt hc s hpc (by rw [r28]; exact ok h8 (by omega))
  rw [r28, r13, ad8, tn (by omega), tn hz] at h1
  exact ⟨s1, h1, by rw [a7, r7, ad8], by rw [a28, r28, ad8], fun a => by rw [m1, r28]⟩

/-- What `so_step` needs: the rests `L`, `R` of two runs at `p`, `q`, and the output place `r`. -/
structure StI (s : MachineState) (eb n : Nat) (K : Nat → Nat) (L R : List Nat) (p q r : Nat) : Prop where
  r6 : s.getReg .x6 = BitVec.ofNat 64 p
  r15 : s.getReg .x15 = BitVec.ofNat 64 (p + 8 * L.length)
  r7 : s.getReg .x7 = BitVec.ofNat 64 q
  r16 : s.getReg .x16 = BitVec.ofNat 64 (q + 8 * R.length)
  r28 : s.getReg .x28 = BitVec.ofNat 64 r
  r13 : s.getReg .x13 = BitVec.ofNat 64 (r + 8 * (L.length + R.length))
  aL : Arr s p (ptr eb L)
  aR : Arr s q (ptr eb R)
  nL : ∀ x ∈ L, x < n
  nR : ∀ x ∈ R, x < n
  ks : Ks s eb n K
  p8 : p % 8 = 0
  q8 : q % 8 = 0
  r8 : r % 8 = 0
  e8 : eb % 8 = 0
  pb : p + 8 * L.length + 8 ≤ MEMORY_BYTES
  qb : q + 8 * R.length + 8 ≤ MEMORY_BYTES
  rb : r + 8 * (L.length + R.length) ≤ MEMORY_BYTES
  eB : eb + 24 * n ≤ MEMORY_BYTES
  dp : p + 8 * L.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ p
  dq : q + 8 * R.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ q
  de : eb + 24 * n ≤ r ∨ r + 8 * (L.length + R.length) ≤ eb

/-- The left head `x` is the next output. -/
theorem StI.left {s u t : MachineState} {eb n p q r x : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K (x :: L) R p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t6 : t.getReg .x6 = BitVec.ofNat 64 (p + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R (p + 8) q (r + 8) := by
  have k : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (x :: L).length = L.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h15 h13 pb rb dp dq de
  exact ⟨t6, by rw [k _ (by simp), h15]; congr 1; omega, by rw [k _ (by simp), h7], by rw [k _ (by simp), h16], t28, by rw [k _ (by simp), h13]; congr 1; omega,
    ((arr_cons.mp aL).2).out hm (by simp; omega) (by simp; omega), aR.out hm (by simp; omega) (by simp; omega), fun y hy => nL y (List.mem_cons_of_mem _ hy), nR,
    ks.out hm eB (by omega), by omega, q8, by omega, e8, by omega, qb, by omega, eB, by omega, by omega, by omega⟩

/-- The right head `y` is the next output. -/
theorem StI.right {s u t : MachineState} {eb n p q r y : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K L (y :: R) p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t7 : t.getReg .x7 = BitVec.ofNat 64 (q + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R p (q + 8) (r + 8) := by
  have k : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (y :: R).length = R.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h16 h13 qb rb dp dq de
  exact ⟨by rw [k _ (by simp), h6], by rw [k _ (by simp), h15], t7, by rw [k _ (by simp), h16]; congr 1; omega, t28, by rw [k _ (by simp), h13]; congr 1; omega,
    aL.out hm (by simp; omega) (by simp; omega), ((arr_cons.mp aR).2).out hm (by simp; omega) (by simp; omega), nL, fun y hy => nR y (List.mem_cons_of_mem _ hy),
    ks.out hm eB (by omega), p8, by omega, by omega, e8, pb, by omega, by omega, eB, by omega, by omega, by omega⟩

/-- One round of `so_step`: the head `m` of the merge goes to `r`, the rests are `L'`, `R'`. -/
theorem stepS (hc : CodeAt image b CODE_sort) {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat} (hpc : s.pc = ad b 24) (h : StI s eb n K L R p q r)
    (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  obtain ⟨u, hu, a29, a30, mu⟩ := sS1 hc s hpc (by rw [h6]; exact ok p8 (by omega)) (by rw [h7]; exact ok q8 (by omega))
  rw [h6, h15, tn (by omega), tn (by omega)] at hu
  rw [h6] at a29
  rw [h7] at a30
  -- the two ways out, from a state `v` that has made its choice
  have goL : ∀ x L₁ v k, L = x :: L₁ → Stp image b k 35 [.x17, .x29, .x30, .x31] s v → k ≤ 11 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) →
      mrg K L R = x :: mrg K L₁ R → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 24 else 42) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → Stp image b k 38 [.x17, .x29, .x30, .x31] s v → k ≤ 12 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) →
      mrg K L R = y :: mrg K L R₁ → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, by rw [mt, if_pos rfl, v30], hm⟩
    have e : (if 0 < L.length + R₁.length then 24 else 42) = if r + 8 < r + 8 * (L.length + (y :: R₁).length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  rcases hL : L with _ | ⟨x, L₁⟩
  · rcases hR : R with _ | ⟨y, R₁⟩
    · subst hL hR; simp at hne
    · rw [← hL, ← hR]
      rw [if_neg (by subst hL; simp)] at hu
      have a0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      exact goR y R₁ u 3 hR ⟨hu.run, hu.pc, hu.regs.mono (by decide)⟩ (by omega) mu (a30.trans a0) (by rw [hL, hR, mrg_nil_left, mrg_nil_left])
  · have x0 := (arr_cons.mp (by rw [hL] at aL; exact aL)).1
    have hl : L.length = L₁.length + 1 := by rw [hL]; rfl
    rw [if_pos (by omega)] at hu
    rcases hR : R with _ | ⟨y, R₁⟩
    · rw [← hL, ← hR]
      obtain ⟨v, hv, mv⟩ := sS2 hc u hu.pc
      rw [hu.keep .x7, hu.keep .x16, h7, h16, tn (by omega), tn (by omega), if_neg (by rw [hR]; simp)] at hv
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega)
        (a29.trans x0) (a30.trans y0)
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
      have hmr := mrg_cons K x y L₁ R₁
      rw [← hL, ← hR] at hmr
      by_cases c : K x ≤ K y
      · rw [if_pos c] at hv hmr
        exact goL x L₁ v (3 + k) hL (hu.trans hv _) (by omega) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
      · rw [if_neg c] at hv hmr
        exact goR y R₁ v (3 + k) hR (hu.trans hv _) (by omega) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr

/-- **`so_step`.** The merge of the two runs goes to `r`. -/
theorem mergeS (hc : CodeAt image b CODE_sort) {eb n : Nat} {K : Nat → Nat} : ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = ad b 24 →
    StI s eb n K L R p q r → ∃ t k, k ≤ 16 * (N + 1) ∧ Stp image b k 42 clS s t ∧ Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, -, hw, ho⟩ := stepS hc hpc h (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hw, ho⟩ := stepS hc hpc h (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, ha, ho'⟩ := ih (by omega) ht.pc hi
    refine ⟨u, k + k', by omega, ht.trans hu clS, ?_, fun a ha => ?_⟩
    · rw [hm]
      refine arr_cons.mpr ⟨?_, ha⟩
      rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact hw
    · have h0 := ha _ (List.mem_singleton.mpr rfl)
      dsimp only at h0
      rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega), ho a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega)]

end Alias29.Images.FieldTree.Sr

end E1SrSortRun

section E1SrSortLoop

/-! # Tree search: the passes of the sort in `ms_twins` -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Two arrays for `m` pointers (one word more must be memory) and `m` entries, apart from each other. -/
structure Geo (a c eb m : Nat) : Prop where
  a8 : a % 8 = 0
  c8 : c % 8 = 0
  e8 : eb % 8 = 0
  ab : a + 8 * m + 8 ≤ MEMORY_BYTES
  cb : c + 8 * m + 8 ≤ MEMORY_BYTES
  eB : eb + 24 * m ≤ MEMORY_BYTES
  ac : a + 8 * m ≤ c ∨ c + 8 * m ≤ a
  ae : a + 8 * m ≤ eb ∨ eb + 24 * m ≤ a
  ce : c + 8 * m ≤ eb ∨ eb + 24 * m ≤ c

theorem Geo.swap {a c eb m : Nat} (h : Geo a c eb m) : Geo c a eb m := ⟨h.c8, h.a8, h.e8, h.cb, h.ab, h.eB, h.ac.symm, h.ce, h.ae⟩

theorem outMono {s t : MachineState} {x y x' y' : Nat} (h : MemEqOutside [(x, y)] s t) (h1 : x' ≤ x) (h2 : y ≤ y') : MemEqOutside [(x', y')] s t := fun a ha =>
  h a fun r hr => by have := ha _ (List.mem_singleton.mpr rfl); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega

/-- `so_run` to `so_step`: the bounds of the two runs. -/
theorem headS (hc : CodeAt image b CODE_sort) {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = ad b 11) (r5 : s.getReg .x5 = BitVec.ofNat 64 (8 * lo)) (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m)) (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (hw : w < m) (hlo : lo < m)
    (hm : 32 * m ≤ 4 * MEMORY_BYTES) :
    ∃ t k, k ≤ 13 ∧ Stp image b k 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧ t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧ ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ Stp image b k 14 [.x15] s t ∧ t.getReg .x15 = BitVec.ofNat 64 (8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    obtain ⟨t, h, e, mt⟩ := sR1 hc s hpc
    rw [r5, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [r5, r14, ad8] at e
    by_cases g : 8 * lo + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨t, 2, by omega, h, by rw [e]; congr 1; omega, mt⟩
    · rw [if_neg g] at h
      obtain ⟨u, h', e', mu⟩ := sR2 hc t h.pc
      exact ⟨u, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, r12]; congr 1; omega, fun x => (mu x).trans (mt x)⟩
  obtain ⟨t, k, hk, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ Stp image b k 17 [.x16] t u ∧ u.getReg .x16 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    obtain ⟨u, h, e, mu⟩ := sR3 hc t ht.pc
    rw [t15, ht.keep .x14, ht.keep .x12, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [t15, ht.keep .x14, r14, ad8] at e
    by_cases g : 8 * min (lo + w) m + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨u, 2, by omega, h, by rw [e]; congr 1; omega, mu⟩
    · rw [if_neg g] at h
      obtain ⟨v, h', e', mv⟩ := sR4 hc u h.pc
      exact ⟨v, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, ht.keep .x12, r12]; congr 1; omega, fun x => (mv x).trans (mu x)⟩
  obtain ⟨u, k', hk', hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  obtain ⟨v, hv, v5, v6, v7, v13, v15, v16, v28, mv⟩ := sR5 hc u hu.pc
  have u15 := (hu.keep .x15).trans t15
  have u10 := (j.keep .x10).trans r10
  have u11 := (j.keep .x11).trans r11
  have u5 := (j.keep .x5).trans r5
  exact ⟨v, k + k' + 7, by omega, j.trans hv _, by rw [v5, u16], by rw [v6, u10, u5, ad8], by rw [v7, u10, u15, ad8], by rw [v13, u11, u16, ad8], by rw [v15, u10, u15, ad8],
    by rw [v16, u10, u16, ad8], by rw [v28, u11, u5, ad8], fun x => (mv x).trans ((mu x).trans (mt x))⟩

/-- Registers of `so_run`. -/
abbrev clR : List Reg := [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_run`.** The runs of length `w` in the rest `l` are merged in pairs. -/
theorem runS (hc : CodeAt image b CODE_sort) {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = ad b 11 → s.getReg .x5 = BitVec.ofNat 64 (8 * lo) → s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c → Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K →
    Runs K w l → ∃ t k l', k ≤ 16 * l.length + 14 * C ∧ Stp image b k 43 clR s t ∧ Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    obtain ⟨s1, k1, hk1, t1, u5, u6, u7, u13, u15, u16, u28, m1⟩ := headS hc hpc r5 r14 r12 r10 r11 hwm (by omega) (by omega)
    generalize hLd : l.take w = L at *
    generalize hRd : (l.drop w).take w = R' at *
    generalize hTd : l.drop (2 * w) = T at *
    have eL : L.length = min w l.length := by rw [← hLd, List.length_take]
    have eR : R'.length = min w (l.length - w) := by rw [← hRd, List.length_take, List.length_drop]
    have eT : T.length = l.length - 2 * w := by rw [← hTd, List.length_drop]
    have e0 : l = L ++ (R' ++ T) := by
      rw [← hLd, ← hRd, ← hTd, show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hA' := hA
    rw [e0, ptr, List.map_append, List.map_append, arr_append, arr_append] at hA'
    obtain ⟨aL, aR, aT⟩ := hA'
    simp only [List.length_map] at aR aT
    have st : StI s1 eb m K L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨u6, by rw [u15]; congr 1; omega, by rw [u7]; congr 1; omega, by rw [u16]; congr 1; omega, u28, by rw [u13]; congr 1; omega, aL.same m1, aR.same m1,
        fun x hx => hl x (by rw [e0]; simp [hx]), fun x hx => hl x (by rw [e0]; simp [hx]), hK.same m1, by omega, by omega, by omega, e8, by omega, by omega, by omega, eB,
        by omega, by omega, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, a2, o2⟩ := mergeS hc N hN t1.pc st
    obtain ⟨s3, t3, m3⟩ := sE hc s2 t2.pc
    have j2 := t1.trans t2 clR
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    rw [t2.keep .x5, u5, j2.keep .x12, r12, tn (by omega), tn (by omega)] at t3
    have j3 := j2.trans t3 clR
    have o3 : MemEqOutside [(c + 8 * lo, c + 8 * lo + 8 * (N + 1))] s s3 := fun x hx => by rw [m3, o2 x hx, m1]
    have hMs := mrg_srt hR.fst hR.snd
    rw [hLd, hRd] at hMs
    have hMl := mrg_length K L R'
    by_cases c3 : 2 * w < l.length
    · rw [if_pos (by omega)] at t3 j3
      have q : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], s3.getReg r = s.getReg r := fun r hr => j3.regs r (by revert r; decide)
      have hRT := hR.rest
      rw [hTd] at hRT
      have eN : N + 1 = 2 * w := by omega
      obtain ⟨t, k, l', hk, ht, al, pl, rl, ol⟩ := ih (s := s3) (lo := lo + 2 * w) (l := T) (by rw [eT]; rw [Nat.mul_succ] at h1; omega) (by omega) (by omega) t3.pc
        (by rw [t3.keep .x5, t2.keep .x5, u5]; congr 1; omega) (by rw [q _ (by simp), r14]) (by rw [q _ (by simp), r12]) (by rw [q _ (by simp), r10]) (by rw [q _ (by simp), r11])
        (by
          have := aT.out o3 (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
          rwa [show a + 8 * lo + 8 * L.length + 8 * R'.length = a + 8 * (lo + 2 * w) by omega] at this)
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 eB (by omega)) hRT
      refine ⟨t, k1 + k2 + 1 + k, mrg K L R' ++ l', by omega, j3.trans ht clR, ?_, ?_, Runs.cons hMs rl (Or.inl (by omega)), fun x hx => ?_⟩
      · rw [ptr, List.map_append, arr_append]
        refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), ?_⟩
        rw [List.length_map, show c + 8 * lo + 8 * (mrg K L R').length = c + 8 * (lo + 2 * w) by omega]; exact al
      · rw [e0, ← List.append_assoc]; exact (mrg_perm K L R').append pl
      · rw [outMono ol (by omega) le_rfl x hx, outMono o3 le_rfl (by omega) x hx]
    · rw [if_neg (by omega)] at j3
      have T0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨s3, k1 + k2 + 1, mrg K L R', by omega, j3, a2.same m3, ?_, ?_, outMono o3 le_rfl (by omega)⟩
      · rw [e0, T0, List.append_nil]; exact mrg_perm K L R'
      · have := Runs.cons (w := 2 * w) (r := []) hMs (fun k => by simp [Srt]) (Or.inr ⟨by omega, rfl⟩)
        rwa [List.append_nil] at this

/-- Registers of `so_pass`. -/
abbrev clP : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_pass`.** After at most `p` passes the pointers are sorted, in one of the two arrays. `R` bounds the number of runs. -/
theorem passS (hc : CodeAt image b CODE_sort) {eb m : Nat} {K : Nat → Nat} : ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → 0 < w → w ≤ 2 * m → m ≤ w * 2 ^ p →
    m ≤ w * R → l.length = m → s.pc = ad b 9 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c → Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l' a', k ≤ p * (16 * m + 21) + 14 * R + 1 ∧ Stp image b k 48 clP s t ∧ (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
      Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by simp at hp; omega)] at ht
    exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by simp at hp; omega), hK.same mt,
      fun x _ => mt x⟩
  | succ p ih =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    have cb := g.cb
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht
    by_cases c1 : w < m
    · rw [if_pos (by omega)] at ht
      obtain ⟨u, hu, u5, mu⟩ := sP2 hc t ht.pc
      have j1 := ht.trans hu clP
      have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
        rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
        · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
        · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
      have q1 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], u.getReg r = s.getReg r := fun r hr => (hu.regs r (by revert r; decide)).trans (ht.regs r (by simp))
      obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := runS hc g hw c1 ((R + 1) / 2) (s := u) (lo := 0) (l := l) (by omega) (by omega) (by omega) hu.pc u5 (by rw [q1 _ (by simp), r14])
        (by rw [q1 _ (by simp), r12]) (by rw [q1 _ (by simp), r10]) (by rw [q1 _ (by simp), r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
      obtain ⟨y, hy, y10, y11, y14, my⟩ := sW hc v hv.pc
      have q2 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], v.getReg r = s.getReg r := fun r hr => (hv.regs r (by revert r; decide)).trans (q1 r hr)
      have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by rw [my, ov x hx, mu, mt]
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w) (R := (R + 1) / 2) (l := l') g.swap (by omega) (by omega)
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hy.pc
        (by rw [y14, q2 _ (by simp), r14, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; omega)
        (by rw [hy.keep .x12, q2 _ (by simp), r12]) (by rw [y10, q2 _ (by simp), r11]) (by rw [y11, q2 _ (by simp), r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
        (hK.out oy g.eB g.ce.symm) rv
      refine ⟨z, 1 + 1 + k + 5 + k', l2, a', ?_, ((j1.trans hv clP).trans hy clP).trans hz clP, ha'.symm, z10, az, pz.trans pv, sz, kz, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · rw [oz x (fun r hr => hx r (by simp at hr ⊢; tauto)), oy x (fun r hr => hx r (by simp at hr ⊢; tauto))]
    · rw [if_neg (by omega)] at ht
      exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by omega), hK.same mt,
        fun x _ => mt x⟩

end Alias29.Images.FieldTree.Sr

end E1SrSortLoop

