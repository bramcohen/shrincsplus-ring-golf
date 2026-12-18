import Uniform2754HighSourceExposure
/-!
Fibre count for a window of free bits, for EVERY length n (amine-s1).  DRAFT, UNTESTED (not built).

`Wide.pointCount` is an injection argument and needs `n ≤ 11` (the 2049 sites).  Here the many-to-one version: the library already has
`fiberCap : (fiber x n r).card ≤ ceiling (2^n)` (Alias29ContactsBits), so the new part is only the transfer from tickets to fibres:

`pointCountFib`:  #{x : H x ∧ site (a+n) = s} * 2^n ≤ #{x : H x} * ceiling (2^n)     for any `a + n ≤ 46`, `H` stable under replacing the window,

by the map (x, b) ↦ replace x a b from the pairs to `H`-tickets: a fibre is read off its window `read (path x) a n` (inside `fiber (site a) n s`), so it has at most
`ceiling (2^n)` points.  `pointAfterFib` is the probability form, `probUnion` the union bound used for site sets and release tags.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace Wide
variable {n : ℕ}

theorem outside (x : Ticket) (a : ℕ) (b : Bits n) (i : ℕ) (h : i < 46) (o : i < a ∨ a+n ≤ i) :
    Event.turn (replace x a b) i = Event.turn x i := by
  change (draw (replace x a b)).2.1 ⟨i,h⟩ = (draw x).2.1 ⟨i,h⟩
  simp only [replace,Equiv.apply_symm_apply,dif_neg (show ¬(a ≤ i ∧ i < a+n) by omega)]

/-- Two tickets that agree outside the window `[a, a+n)` and inside it (as read from the path) are equal. -/
theorem replaceInj (k : Fin 3) (x y : Ticket) (a : ℕ) (b : Bits n) (hi : a+n ≤ 46)
    (e : replace x a b = replace y a b)
    (w : read (Event.path k x) a n = read (Event.path k y) a n) : x = y := by
  apply sampleInj
  have o1 := owner x a b
  have o2 := owner y a b
  have r1 := ranks x a b
  have r2 := ranks y a b
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1.1 = y.1.1
    rw [← o1,← o2,e]
  · funext i
    by_cases hw : a ≤ i.val ∧ i.val < a+n
    · have t := congrFun w ⟨i.val-a,by omega⟩
      have q : a+(i.val-a) = i.val := by omega
      change Event.turn x (a+(i.val-a)) = Event.turn y (a+(i.val-a)) at t
      rw [q] at t
      exact t
    · have p := outside x a b i.val i.isLt (by omega)
      have p' := outside y a b i.val i.isLt (by omega)
      change Event.turn x i.val = Event.turn y i.val
      rw [← p,← p',e]
  · change x.2 = y.2
    rw [← r1,← r2,e]

theorem pointCountFib (k : Fin 3) {a : ℕ} (hi : a+n ≤ 46) (s : Site) (T : Finset Ticket)
    (stable : ∀ x ∈ T, ∀ b : Bits n, replace x a b ∈ T) :
    (T.filter (fun x => (Event.path k x).site (a+n) = s)).card * 2^n ≤
      T.card * ceiling (2^n) := by
  obtain ⟨Z,hZ⟩ : ∃ Z : Finset (Ticket × Bits n),
      Z = (T.filter (fun x => (Event.path k x).site (a+n) = s)) ×ˢ
        (univ : Finset (Bits n)) := ⟨_,rfl⟩
  have memZ (z : Ticket × Bits n) : z ∈ Z ↔ z.1 ∈ T ∧ (Event.path k z.1).site (a+n) = s := by
    rw [hZ]
    simp only [mem_product,mem_filter,mem_univ,and_true]
  obtain ⟨f,hf⟩ : ∃ f : Ticket × Bits n → Ticket, ∀ z, f z = replace z.1 a z.2 :=
    ⟨fun z => replace z.1 a z.2,fun _ => rfl⟩
  have fib : ∀ y ∈ Z.image f, (Z.filter (fun z => f z = y)).card ≤ ceiling (2^n) := by
    intro y _
    refine le_trans ?_ (fiberCap ((Event.path k y).site a).val n s.val)
    refine card_le_card_of_injOn (fun z => read (Event.path k z.1) a n) ?_ ?_
    · intro z m
      have m' := mem_filter.mp (Finset.mem_coe.mp m)
      have hs := ((memZ z).mp m'.1).2
      have e1 : replace z.1 a z.2 = y := (hf z).symm.trans m'.2
      have st : (Event.path k y).site a = (Event.path k z.1).site a := by
        rw [← e1]
        exact start k z.1 a z.2 le_rfl (by omega)
      have pos := position (Event.path k z.1) a n
      rw [hs] at pos
      refine Finset.mem_coe.mpr ?_
      unfold fiber
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold endpoint
      rw [st]
      exact pos.symm
    · intro z m z' m' e
      have a1 := mem_filter.mp (Finset.mem_coe.mp m)
      have a2 := mem_filter.mp (Finset.mem_coe.mp m')
      have h1 : replace z.1 a z.2 = y := (hf z).symm.trans a1.2
      have h2 : replace z'.1 a z'.2 = y := (hf z').symm.trans a2.2
      have b1 : z.2 = read (Event.path k y) a n := by
        rw [← h1]
        exact (extract k z.1 a z.2 hi).symm
      have b2 : z'.2 = read (Event.path k y) a n := by
        rw [← h2]
        exact (extract k z'.1 a z'.2 hi).symm
      have hb : z.2 = z'.2 := b1.trans b2.symm
      rw [← hb] at h2
      exact Prod.ext (replaceInj k z.1 z'.1 a z.2 hi (h1.trans h2.symm) e) hb
  have h1 := card_le_mul_card_image Z (ceiling (2^n)) fib
  have h2 : (Z.image f).card ≤ T.card := by
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_image.mp hy
    rw [← hzy,hf]
    exact stable z.1 ((memZ z).mp hz).1 z.2
  have e2 : (univ : Finset (Bits n)).card = 2^n := by
    rw [card_univ]
    exact bitCount n
  have h3 : Z.card = (T.filter (fun x => (Event.path k x).site (a+n) = s)).card * 2^n :=
    calc Z.card = _ := congrArg Finset.card hZ
      _ = (T.filter (fun x => (Event.path k x).site (a+n) = s)).card *
          (univ : Finset (Bits n)).card := card_product _ _
      _ = _ := by rw [e2]
  calc (T.filter (fun x => (Event.path k x).site (a+n) = s)).card * 2^n = Z.card := h3.symm
    _ ≤ ceiling (2^n) * (Z.image f).card := h1
    _ ≤ ceiling (2^n) * T.card := Nat.mul_le_mul_left _ h2
    _ = T.card * ceiling (2^n) := mul_comm _ _

end Wide

set_option linter.constructorNameAsVariable false in
theorem pointAfterFib {k : Fin 3} {r t : ℕ} {H : Ticket → Prop} (h : Exposed k r H) (u : r ≤ t)
    (v : t ≤ 46) (s : Site) :
    probability (fun x => H x ∧ (Event.path k x).site t = s) ≤
      probability H * ((ceiling (2^(t-r)) : ℚ) / 2^(t-r)) := by
  have eq : r+(t-r) = t := by omega
  have z := Wide.pointCountFib k (n := t-r) (a := r) (by omega) s (univ.filter H) (fun x hx b => by
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact h r le_rfl _ x b hx)
  rw [filter_filter,eq] at z
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have eg (x : Ticket) : Masks.ind (H x ∧ (Event.path k x).site t=s) =
      if H x ∧ (Event.path k x).site t=s then (1:ℚ) else 0 := by
    unfold Masks.ind;split_ifs <;> rfl
  simp only [probability,avg,eg]
  unfold Masks.ind
  rw [←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  simp only [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast z

/-- Union bound for probabilities over a finite family. -/
theorem probUnion {A ι : Type} [Fintype A] (R : Finset ι) (Q : ι → A → Prop) :
    probability (fun x => ∃ s ∈ R, Q s x) ≤ ∑ s ∈ R, probability (Q s) := by
  unfold probability avg
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  unfold Masks.ind
  by_cases hp : ∃ s ∈ R, Q s x
  · rw [if_pos hp]
    obtain ⟨s,hs,hq⟩ := hp
    calc (1:ℚ) = if Q s x then 1 else 0 := by rw [if_pos hq]
      _ ≤ ∑ s ∈ R, if Q s x then (1:ℚ) else 0 :=
        single_le_sum (f := fun s => if Q s x then (1:ℚ) else 0)
          (fun s _ => by split_ifs <;> norm_num) hs
  · rw [if_neg hp]
    exact sum_nonneg fun s _ => by split_ifs <;> norm_num

#print axioms Wide.pointCountFib
#print axioms pointAfterFib
#print axioms probUnion
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
