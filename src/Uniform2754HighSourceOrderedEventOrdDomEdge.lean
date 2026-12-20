import Uniform2754HighSourceOrderedEventOrdDomReal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def Tag.flags (t : Tag) : Flags := ⟨t.old,t.last,t.seen,t.hit⟩

structure MatchRates (d : Data) (r : Rates) : Prop where
  hu : d.u = rate
  hx : d.xi = 6
  hl : d.lam = 6
  hs : d.ks = (r.s : ℝ) / G
  ht : d.kt = (r.k : ℝ) / G

structure Matches (d : Data) (x : Coord) (v : SiteData) : Prop where
  base : d.base x ≤ (v.base : ℝ) / G
  hit : par x ∈ d.source ↔ v.touch = true

variable {d : Data} {r : Rates} {x : Coord} {v : SiteData}

theorem next_match (hm : Matches d x v) (t : Tag) (w : Bool) :
    (t.next v.touch w).flags = nextFlags d t.flags x w := by
  simp [Tag.next, Tag.flags, nextFlags, hm.hit]

theorem charge_match (hr : MatchRates d r) (hm : Matches d x v) (t : Tag) (w : Bool) :
    (charge r t v.touch w : ℝ) / G = fee d t.flags x w := by
  have hg := gpos.ne'
  cases w
  · simp [charge, fee, Tag.flags, hg]
  · simp only [fee, Tag.flags, charge, hm.hit, hr.hx, hr.hs, hr.hl]
    cases t.old <;> cases t.hit <;> cases v.touch <;> norm_num <;> ring

theorem act_match (hr : MatchRates d r) (hm : Matches d x v) (t : Tag) (w : Bool) :
    activity d x t.flags.older w ≤ (activityN r v.base t w : ℝ) / G := by
  simp only [activity, activityN, Nat.cast_add, add_div, Tag.flags, hr.ht]
  apply add_le_add hm.base
  cases w <;> cases t.old <;> simp

def rescale (a : ℝ) (M : Mat) : Mat := fun i j => a * M i j

def Node.bound (p : Node) (n : ℕ) := rescale (growth p.fast ^ n) p.mat.real

theorem bound_nn (p : Node) (n : ℕ) (i j : St) : 0 ≤ p.bound n i j :=
  mul_nonneg (pow_nonneg (growth_pos _).le _) (real_nn _ _ _)

theorem exit_bound {p q : Node} (hh : exitOK p q = true) (i j : St) :
    p.bound 980 i j ≤ q.bound 0 i j := by
  simp only [exitOK, Bool.and_eq_true] at hh
  let a := if p.fast then 15 else 102
  have h : exitRow a (p.mat.row i) (q.mat.row i) = true := by
    cases i
    · exact hh.1.1.2
    · exact hh.1.2
    · exact hh.2
  simp only [Node.bound, rescale, pow_zero, one_mul]
  have hg : growth p.fast ^ 980 ≤ (a : ℝ)/100 := by
    simpa [a, apply_ite Nat.cast] using growth_end p.fast
  exact (mul_le_mul_of_nonneg_right hg (real_nn _ i j)).trans (exitRow_real h j)


theorem edge_bound (hd : Valid d) (hr : MatchRates d r) (hm : Matches d x v)
    {p q : Node} {loop w : Bool} (he : edge r v loop w p q = true)
    {n : ℕ} (hn : loop = false → n = 0) (i j : St) :
    push d.u (activity d x p.tag.flags.older w) (p.bound n) i j ≤
      fee d p.tag.flags x w * q.bound (if loop then n+1 else 0) i j := by
  simp only [edge, Bool.and_eq_true] at he
  have hb : 0 ≤ activity d x p.tag.flags.older w := by
    apply add_nonneg (hd.hb _)
    split
    · exact hd.ht
    · exact le_rfl
  have ha : 0 < (if loop then denominator q.fast else 1) := by
    cases loop <;> cases q.fast <;> decide
  have hp : growth p.fast ^ n ≤ growth q.fast ^ n := by
    cases hl : loop
    · simp [hn hl]
    · apply pow_le_pow_left₀ (growth_pos _).le
      have hf := he.1.2
      rw [hl] at hf
      cases hp : p.fast <;> cases hq : q.fast <;>
          simp [hp, hq] at hf <;> norm_num [growth, numerator, denominator]
  have hpush := push_bound (M := p.bound n) (N := p.mat.real) hd.hu hb
    (act_match hr hm p.tag w) (real_nn _)
    (pow_nonneg (growth_pos p.fast).le n) (fun _ _ => le_rfl) i j
  rw [hr.hu] at hpush ⊢
  have ht := matOK_real he.2 ha i j
  refine hpush.trans ((mul_le_mul_of_nonneg_left ht
    (pow_nonneg (growth_pos _).le n)).trans ?_)
  rw [← charge_match hr hm, Node.bound, rescale]
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg gpos.le (Nat.cast_nonneg _)))
    (real_nn _ _ _))).trans ?_
  cases loop
  · simp [hn rfl]
  · simp only [if_true, pow_succ, Nat.cast_mul, growth, div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)

#print axioms edge_bound
open Finset

theorem target_bound (c : Coord) {u : ℝ} (hu : 0 ≤ u) {a : Coord → ℝ} (ha : ∀ x, 0 ≤ a x)
    (W : Finset Coord) (n : ℕ) (i j : St) :
    total c u 6 a W n i j + 5 * oneWord c u a ∅ n i j ≤
      6 * total c u 6 a ∅ n i j := by
  let L := (win c n).powerset
  have h0 : (∅ : Finset Coord) ∈ L := mem_powerset.mpr (empty_subset _)
  have he : 5 * oneWord c u a ∅ n i j =
      ∑ P ∈ L, if P = ∅ then 5 * oneWord c u a P n i j else 0 := by simp [h0]
  unfold total
  rw [he, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro P _
  have h := word_nn hu ha c P n i j
  by_cases hem : P = ∅
  · subst P
    simp [bonus]
    linarith
  · simp only [bonus, hem, if_false, notMem_empty, and_false, exists_false]
    split <;> linarith

def noTargets (i j : St) : ℕ :=
  match i, j with
  | .E, .E | .O2, .E => 1
  | _, _ => 0

theorem empty_word (c : Coord) (u : ℝ) (a : Coord → ℝ) (i j : St) :
    oneWord c u a ∅ 4 i j = (noTargets i j : ℝ) := by
  cases i <;> cases j <;> norm_num [oneWord, off, unit, noTargets,
    (show St.E ≠ St.O2 by intro h; cases h), (show St.O1 ≠ St.E by intro h; cases h),
    (show St.O1 ≠ St.O2 by intro h; cases h), (show St.O2 ≠ St.E by intro h; cases h)]

#print axioms target_bound
def scaleN (n : ℕ) : ℝ := ((G : ℝ)*100000)^n

theorem scaleN_pos (n : ℕ) : 0 < scaleN n := by
  have := gpos
  unfold scaleN
  positivity

def raw (m : Matrix) (n : ℕ) : Mat := fun i j => (m.row i).val j / scaleN n

theorem raw_nn (m : Matrix) (n : ℕ) (i j : St) : 0 ≤ raw m n i j := by
  have := scaleN_pos n
  cases j <;> simp only [raw, Row.val] <;> positivity

theorem seed_push (p : Seed) (r : Rates) (v : ℕ) (w : Bool) (n : ℕ) :
    raw (seedStep r p v w).mat (n+1) =
    push rate ((activityN r v p.tag w : ℝ) / G) (raw p.mat n) := by
  funext i j
  have hg := gpos
  have hn := (scaleN_pos n).ne'
  have h : (seedStep r p v w).mat.row i =
      advanceRow (activityN r v p.tag w) (p.mat.row i) := by cases i <;> rfl
  have he : scaleN (n+1) = scaleN n * (G*100000 : ℝ) := pow_succ _ _
  cases j <;> simp only [raw, h, he, push, rate, Row.val, off, onSite, advanceRow,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] <;> field_simp <;> ring

theorem seed_price (p : Seed) (r : Rates) (v : ℕ) (w : Bool) (n : ℕ) :
    ((seedStep r p v w).price : ℝ) / scaleN (n+1) =
      (p.price / scaleN n) * (charge r p.tag false w / (G : ℝ)) := by
  have hg := gpos
  have hn := scaleN_pos n
  have he : scaleN (n+1) = scaleN n * (G*100000 : ℝ) := pow_succ _ _
  simp only [seedStep, he, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem seed_ineq {p : Seed} {q : Node} (h : seedOK p q = true) (i j : St) :
    6 * raw p.mat 4 i j ≤ (p.price / scaleN 4) * q.mat.real i j +
       5 * (noTargets i j : ℝ) := by
  simp only [seedOK, seedRow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh : 6*(p.mat.row i).val j * G ≤ (q.mat.row i).val j * p.price +
      5 * scaleN 4 * noTargets i j * G := by
    cases i <;> cases j <;> simp only [Matrix.row, Row.val, noTargets, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_mul, add_zero, mul_one, scaleN]
    · exact_mod_cast h.1.1.2.1.1
    · exact_mod_cast h.1.1.2.1.2
    · exact_mod_cast h.1.1.2.2
    · simpa using (show (6:ℝ)*p.mat.f.x*G ≤ q.mat.f.x*(p.price:ℝ) + 0 * G by
        exact_mod_cast h.1.2.1.1)
    · exact_mod_cast h.1.2.1.2
    · exact_mod_cast h.1.2.2
    · exact_mod_cast h.2.1.1
    · exact_mod_cast h.2.1.2
    · exact_mod_cast h.2.2
  have hg := gpos
  have hn := scaleN_pos 4
  unfold raw Matrix.real
  field_simp
  linarith only [hh]

#print axioms seed_ineq

variable {d : Data} {r : Rates} {l : Layer}
theorem init_aux (hd : Valid d) (hr : MatchRates d r) (P : Finset Coord)
    (vs : List ℕ) (n : ℕ) (p : Seed) (hlen : n + vs.length = 4)
    (hcover : ∀ i (hi : i < vs.length), Matches d (d.c + ((n+i : ℕ) : Coord)) ⟨vs[i],false⟩)
    (hflags : p.tag.flags = flags d P n)
    (hprice : (p.price : ℝ) / scaleN n = price d P n)
    (hraw : ∀ i j, total d.c d.u 6 (act d P) ∅ n i j ≤ raw p.mat n i j)
    (hcheck : seeds r l p vs = true) :
    ∃ q ∈ l, q.tag.flags = flags d P 4 ∧
      ∀ i j, total d.c d.u d.xi (act d P) d.target 4 i j ≤ price d P 4 * q.bound 0 i j := by
  induction vs generalizing p n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst n
    rw [seeds, List.any_eq_true] at hcheck
    obtain ⟨q,hq,hok⟩ := hcheck
    have ht : p.tag = q.tag := by
      simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1
    refine ⟨q,hq,ht ▸ hflags,?_⟩
    intro i j
    have hb := target_bound d.c hd.hu (act_nn hd P) d.target 4 i j
    rw [empty_word] at hb
    have hh := seed_ineq hok i j
    rw [hprice] at hh
    simp only [hr.hx, Node.bound, rescale, pow_zero, one_mul]
    linarith only [hb, hh, hraw i j]
  | cons v vs ih =>
    simp only [List.length_cons] at hlen
    have hm := hcover 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hm
    let w := decide (selected P (d.c+n))
    have hw : (w = true) = selected P (d.c+n) := propext decide_eq_true_iff
    have hc : seeds r l (seedStep r p v w) vs = true := by
      rw [seeds, Bool.and_eq_true] at hcheck
      cases w
      · exact hcheck.1
      · exact hcheck.2
    refine ih (n+1) (seedStep r p v w) (by omega) ?_ ?_ ?_ ?_ hc
    · intro i hi
      have hh := hcover (i+1) (by simp [hi])
      rw [show n+1+i=n+(i+1) by omega]
      exact hh
    · rw [flags_next, ← hflags, ← hw]
      exact next_match hm _ _
    · rw [price_next _ _ (by omega), seed_price, hprice, ← hflags, ← hw]
      exact congrArg (price d P n * ·) (charge_match hr hm _ _)
    · intro i j
      rw [total_step _ _ _ _ _ (by omega) (by simp), seed_push]
      have he : act d P (d.c+n) = activity d (d.c+n) p.tag.flags.older w := by
        rw [hflags, hw]
        rfl
      have hu := push_bound hd.hu (act_nn hd P (d.c+n))
        (he.le.trans (act_match hr hm _ _)) (raw_nn p.mat n)
        zero_le_one (by simpa only [one_mul] using hraw) i j
      simpa only [hr.hu, one_mul] using hu

#print axioms init_aux
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
