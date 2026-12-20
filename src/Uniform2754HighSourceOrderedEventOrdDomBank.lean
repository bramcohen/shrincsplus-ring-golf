import Uniform2754HighSourceOrderedEventOrdDomEdge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def index (n : ℕ) :=
  if n < 10 then n-4 else if n < 990 then 6 else
    if n < 1060 then n-983 else if n < 2040 then 77 else n-1962

def offset (n : ℕ) :=
  if n < 10 then 0 else if n < 990 then n-10 else
    if n < 1060 then 0 else if n < 2040 then n-1060 else 0

theorem schedule {n : ℕ} (lo : 4 ≤ n) (hi : n < 2049) :
    index n < 87 ∧
    ((repeated (index n) = false ∧ offset n = 0 ∧ index (n+1) = index n + 1 ∧ offset (n+1) = 0) ∨
     (repeated (index n) = true ∧
       ((index (n+1) = index n ∧ offset (n+1) = offset n + 1) ∨
        (index (n+1) = index n + 1 ∧ offset (n+1) = 0 ∧ offset n+1 = 980)))) := by
  simp only [index, offset, repeated, Bool.or_eq_true, beq_iff_eq,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  split_ifs <;> omega

structure Covers (d : Data) (z : Profile) : Prop where
  rates : MatchRates d z.rates
  four : z.first.length = 4
  init : ∀ i (hi : i < z.first.length), Matches d (d.c+i) ⟨z.first[i],false⟩
  rest : ∀ n : ℕ, 4 ≤ n → n < 2049 → Matches d (d.c+n) (siteAt z (index n))

abbrev Family := Bool → Bool → List Layer

def frontier (f : Family) : Bank := fun a b n s M =>
  ∃ p ∈ layerAt (f (decide a) (decide b)) (index n),
    p.tag.flags = s ∧ M = p.bound (offset n)

variable {z : Profile} {d : Data} {f : Family}

theorem start_bank (hd : Valid d) (hz : Covers d z)
    (h : ∀ a b, checked z a b (f a b) = true) (P : Finset Coord) :
    ∃ M, frontier f (selected P (d.c-2)) (selected P (d.c-1)) 4 (flags d P 4) M ∧
      ∀ i j, total d.c d.u d.xi (act d P) d.target 4 i j ≤ price d P 4 * M i j := by
  let a := decide (selected P (d.c-2))
  let b := decide (selected P (d.c-1))
  have hh := h a b
  simp only [checked, Bool.and_eq_true] at hh
  have hh0 : (start a b).tag.flags = flags d P 0 := by
    simp [start, Tag.flags, flags, a, b, visited, win, Finset.Nonempty]
  have hh1 : ((start a b).price : ℝ) / scaleN 0 = price d P 0 := by
    simp [start, scaleN, price, visited, win, bonus]
  have hh2 : ∀ i j, total d.c d.u 6 (act d P) ∅ 0 i j ≤ raw (start a b).mat 0 i j := by
    intro i j
    simp [total, win, oneWord, bonus, raw, scaleN, start, unit]
    cases i <;> cases j <;> simp [Matrix.row, Row.val]
  obtain ⟨p,hp,ht,hb⟩ := init_aux hd hz.rates P z.first 0 (start a b)
    (by rw [zero_add, hz.four]) (by simpa using hz.init) hh0 hh1 hh2 hh.1.1
  exact ⟨p.bound 0, ⟨p,hp,ht,rfl⟩, hb⟩

theorem end_bank (h : ∀ a b, checked z a b (f a b) = true)
    {s : Flags} {M : Mat} (hm : frontier f s.older s.last 2049 s M) (hs : s.seen) :
    tr M ≤ 1 := by
  obtain ⟨p,hp,rfl,rfl⟩ := hm
  have hh := h (decide p.tag.flags.older) (decide p.tag.flags.last)
  simp only [checked, Bool.and_eq_true, closeOK, List.all_eq_true] at hh
  have hc := hh.2 p hp
  change p.tag.seen = true at hs
  simp [Tag.flags, hs] at hc
  have hg := gpos
  change tr (p.bound 0) ≤ 1
  simp only [tr, Node.bound, rescale, pow_zero, one_mul, Matrix.real, Matrix.row, Row.val]
  rw [← add_div, ← add_div, div_le_iff₀ hg, one_mul]
  exact_mod_cast hc

theorem pick {r : Rates} {x : SiteData} {loop : Bool} {l l' : Layer}
    (hc : checkStep r x loop l l' = true) {p : Node} (hp : p ∈ l) (w : Bool) :
    ∃ q ∈ (if loop then l else l'), edge r x loop w p q = true := by
  simp only [checkStep, List.all_eq_true, Bool.and_eq_true] at hc
  have h := (hc p hp).1
  have he : ((if loop then l else l')[if w then p.yes else p.no]?).any
      (edge r x loop w p) = true := by cases w; exact h.1; exact h.2
  cases hg : (if loop then l else l')[if w then p.yes else p.no]? with
  | none => simp [hg] at he
  | some q => exact ⟨q,List.mem_of_getElem? hg, by simpa [hg] using he⟩

theorem pick_exit {r : Rates} {x : SiteData} {l l' : Layer}
    (hc : checkStep r x true l l' = true) {p : Node} (hp : p ∈ l) :
    ∃ q ∈ l', exitOK p q = true := by
  simp only [checkStep, List.all_eq_true, Bool.and_eq_true] at hc
  have he := (hc p hp).2
  cases hg : l'[p.leave]? with
  | none => simp [hg] at he
  | some q => exact ⟨q,List.mem_of_getElem? hg, by simpa [hg] using he⟩

theorem certificate (hd : Valid d) (hz : Covers d z)
    (h : ∀ a b, checked z a b (f a b) = true) : Certificate d (frontier f) where
  initial := start_bank hd hz h
  nn := by
    rintro a b n s M ⟨p,_,_,rfl⟩
    exact bound_nn p _
  close := fun _ _ hm hs => end_bank h hm hs
  step := by
    rintro a b n s M hlo hhi ⟨p,hp,rfl,rfl⟩ bit
    obtain ⟨hi,hcases⟩ := schedule hlo hhi
    have hm := hz.rest n hlo hhi
    have hh := h (decide a) (decide b)
    simp only [checked, Bool.and_eq_true, List.all_eq_true] at hh
    have hc := hh.1.2 (index n) (List.mem_range.mpr hi)
    let w := decide bit
    have hw : (w = true) = bit := propext decide_eq_true_iff
    obtain ⟨q,hq,he⟩ := pick hc hp w
    have ht : q.tag.flags = nextFlags d p.tag.flags (d.c+n) bit := by
      have hh := he
      simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at hh
      rw [hh.1.1, next_match hm, hw]
    have hn : repeated (index n) = false → offset n = 0 := by
      rcases hcases with h0|h1
      · exact fun _ => h0.2.1
      · simp [h1.1]
    have hb := edge_bound hd hz.rates hm he hn
    rw [hw] at hb
    rcases hcases with ⟨h0,_,hi',ho⟩|⟨h1,h1'⟩
    · rw [h0, if_neg (by decide)] at hq
      simp only [h0, Bool.false_eq_true, if_false] at hb
      exact ⟨q.bound 0, ⟨q,by rw [hi']; exact hq,ht,by rw [ho]⟩,hb⟩
    · simp only [h1, if_true] at hb hq hc
      rcases h1' with ⟨hi',ho⟩|⟨hi',ho,he'⟩
      · exact ⟨q.bound (offset n+1), ⟨q,by rw [hi']; exact hq,ht,by rw [ho]⟩,hb⟩
      · obtain ⟨t,ht',hx⟩ := pick_exit hc hq
        have hn : q.tag = t.tag := by
          simp only [exitOK, Bool.and_eq_true, decide_eq_true_eq] at hx
          exact hx.1.1.1
        refine ⟨t.bound 0, ⟨t,by rw [hi']; exact ht',by rw [← hn]; exact ht,by rw [ho]⟩,?_⟩
        intro i j
        rw [he'] at hb
        apply (hb i j).trans
        apply mul_le_mul_of_nonneg_left (exit_bound hx i j)
        rw [← hw, ← charge_match hz.rates hm]
        exact div_nonneg (Nat.cast_nonneg _) gpos.le

theorem checked_slice (hd : Valid d) (hz : Covers d z)
    (h : ∀ a b, checked z a b (f a b) = true)
    {B : ℝ} {orph : Site → ℝ} (hB : 0 ≤ B) (ho : ∀ x, 0 ≤ orph x)
    (rootKid : Finset Site)
    (hbase : ∀ x, orph x * B * d.kt + (if x ∈ rootKid then d.kt else 0) ≤ d.base (cc x)) :
    SliceStep d.lam d.ks d.kt d.xi d.u B d.source d.target orph rootKid curRS nxtRS :=
  slice_step hd (certificate hd hz h) hB ho rootKid hbase

#print axioms checked_slice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
