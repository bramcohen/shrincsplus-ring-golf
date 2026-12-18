import Uniform2754HighSourceOrderedEventHist
/-!
The assembly: connected histories (danieljperry-c1).
No `sorry`.  Additive.  Imports `...OrderedEventHist`.

Nodes of a history `h : Fin n -> Finset Site` are the pairs `(i, x)` with `x ∈ h i`.  Two nodes are
linked (`Lnk`) when they have the same `i` and are partners (either direction), or their dates are
consecutive and one is a kid of the other.  Roots are not nodes: a bond or a kid relation to a
root stays inside the component of the node.

* `HSep`, `HW_union_le` : two histories that do not touch (disjoint slices, no partner pair and
  no parent-kid pair across) satisfy `HW (h1 ∪ h2) <= HW h1 * HW h2`.
* `Conn c` : some node of `c` reaches every node of `c` through nodes of `c`.
* `compOf`, `restOf`, `compOf_conn`, `compOf_sep` : the component of a node and the rest.
* `GC_le_one_add` (**assembly**) : with `Z = GC n t ∅` and `W = sum over connected c of HW c`,
  `Z <= 1 + W * Z` (a nonempty history is its first component and a rest that does not touch it).
* `GC_le_of_conn_sum` : `W <= 3/13` gives `GC n t ∅ <= 13/10`.
* `GC_le_of_split` : the same with the connected histories split by any predicate `Spec`
  (special part `<= ws`, ordinary part `<= wo`, `ws + wo <= 3/13`).
* `pairsOf_roots_zero` : at most one root per date gives the hypothesis `pairsOf (roots t) = 0`.
Rules used: no `congr` on sums, no `tauto` on membership goals (recursion depth), explicit cases.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- Two slices of one date do not touch: disjoint and no partner pair across. -/
def SepS (A B : Finset Site) : Prop :=
  Disjoint A B ∧ (∀ x ∈ A, sh x ∉ B) ∧ (∀ x ∈ B, sh x ∉ A)

/-- No kid of a node of `A` lies in the next slice `B`. -/
def SepK (A B : Finset Site) : Prop := ∀ x ∈ A, ∀ b : Bool, step x b ∉ B

/-- Two histories (with their first slices) do not touch. -/
def HSep (n : ℕ) (T1 T2 : Finset Site) (h1 h2 : Fin n → Finset Site) : Prop :=
  SepS T1 T2 ∧ (∀ i, SepS (h1 i) (h2 i)) ∧
  (∀ i : Fin n, i.val = 0 → SepK T1 (h2 i) ∧ SepK T2 (h1 i)) ∧
  (∀ i j : Fin n, j.val = i.val + 1 → SepK (h1 i) (h2 j) ∧ SepK (h2 i) (h1 j))

theorem HW_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      0 ≤ HW q r F roots a b n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T h
    simp only [HW]
    split_ifs
    · exact pow_nonneg (by linarith [ha t]) _
    · exact le_rfl
  | succ n ih =>
    intro t T h
    simp only [HW]
    refine mul_nonneg (pow_nonneg (by linarith [ha t]) _)
      (mul_nonneg (pow_nonneg (by linarith [hb t]) _) ?_)
    split_ifs
    · exact mul_nonneg (pow_nonneg (div_nonneg (hr.hF _) (hr.hκ0 t)) _) (ih _ _ _)
    · exact le_rfl

theorem pairsOf_union_le {T1 T2 : Finset Site} (hs : SepS T1 T2) (R : Finset Site) :
    pairsOf (T1 ∪ T2 ∪ R) ≤ pairsOf (T1 ∪ R) + pairsOf (T2 ∪ R) := by
  unfold pairsOf
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
  have h1 := hs.2.1 x
  have h2 := hs.2.2 x
  obtain ⟨hx1, hx2⟩ := hx
  rcases hx1 with (hx1 | hx1) | hx1
  · rcases hx2 with (hy | hy) | hy
    · exact Or.inl ⟨Or.inl hx1, Or.inl hy⟩
    · exact absurd hy (h1 hx1)
    · exact Or.inl ⟨Or.inl hx1, Or.inr hy⟩
  · rcases hx2 with (hy | hy) | hy
    · exact absurd hy (h2 hx1)
    · exact Or.inr ⟨Or.inl hx1, Or.inl hy⟩
    · exact Or.inr ⟨Or.inl hx1, Or.inr hy⟩
  · rcases hx2 with (hy | hy) | hy
    · exact Or.inl ⟨Or.inr hx1, Or.inl hy⟩
    · exact Or.inr ⟨Or.inr hx1, Or.inl hy⟩
    · exact Or.inl ⟨Or.inr hx1, Or.inr hy⟩

theorem card_union_inter {T1 T2 : Finset Site} (hd : Disjoint T1 T2) (R : Finset Site) :
    ((T1 ∪ T2) ∩ R).card = (T1 ∩ R).card + (T2 ∩ R).card := by
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- The weight of two histories that do not touch is at most the product of their weights. -/
theorem HW_union_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T1 T2 : Finset Site) (h1 h2 : Fin n → Finset Site),
      HSep n T1 T2 h1 h2 →
      HW q r F roots a b n t (T1 ∪ T2) (fun i => h1 i ∪ h2 i) ≤
        HW q r F roots a b n t T1 h1 * HW q r F roots a b n t T2 h2 := by
  intro n
  induction n with
  | zero =>
    intro t T1 T2 h1 h2 hsep
    have hn1 := HW_nonneg hr roots ha hb 0 t T1 h1
    have hn2 := HW_nonneg hr roots ha hb 0 t T2 h2
    by_cases hsub : T1 ∪ T2 ⊆ roots t
    · have h1s : T1 ⊆ roots t := Finset.subset_union_left.trans hsub
      have h2s : T2 ⊆ roots t := Finset.subset_union_right.trans hsub
      have e0 : HW q r F roots a b 0 t (T1 ∪ T2) (fun i => h1 i ∪ h2 i) =
          (1 + a t) ^ ((T1 ∪ T2) ∩ roots t).card := by
        simp only [HW]; exact if_pos hsub
      have e1 : HW q r F roots a b 0 t T1 h1 = (1 + a t) ^ (T1 ∩ roots t).card := by
        simp only [HW]; exact if_pos h1s
      have e2 : HW q r F roots a b 0 t T2 h2 = (1 + a t) ^ (T2 ∩ roots t).card := by
        simp only [HW]; exact if_pos h2s
      rw [e0, e1, e2, card_union_inter hsep.1.1, pow_add]
    · have e0 : HW q r F roots a b 0 t (T1 ∪ T2) (fun i => h1 i ∪ h2 i) = 0 := by
        simp only [HW]; exact if_neg hsub
      rw [e0]
      exact mul_nonneg hn1 hn2
  | succ n ih =>
    intro t T1 T2 h1 h2 hsep
    obtain ⟨hS, hall, htop, hpair⟩ := hsep
    have hn1 := HW_nonneg hr roots ha hb (n + 1) t T1 h1
    have hn2 := HW_nonneg hr roots ha hb (n + 1) t T2 h2
    by_cases hc : h1 0 ∪ h2 0 ⊆ kids (T1 ∪ T2 ∪ roots t) ∧
        coreOK (roots t) (T1 ∪ T2) (h1 0 ∪ h2 0)
    swap
    · have e0 : HW q r F roots a b (n + 1) t (T1 ∪ T2) (fun i => h1 i ∪ h2 i) = 0 := by
        simp only [HW]
        rw [if_neg hc]
        simp
      rw [e0]
      exact mul_nonneg hn1 hn2
    · obtain ⟨hk, hco⟩ := hc
      have ht0 := htop 0 rfl
      have hk1 : h1 0 ⊆ kids (T1 ∪ roots t) := by
        intro c hc1
        obtain ⟨x, hx, bb, hxb⟩ := (mem_kids _ _).1 (hk (Finset.mem_union_left _ hc1))
        refine (mem_kids _ _).2 ⟨x, ?_, bb, hxb⟩
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact Or.inl hx
        · exact absurd (hxb ▸ hc1) (ht0.2 x hx bb)
        · exact Or.inr hx
      have hk2 : h2 0 ⊆ kids (T2 ∪ roots t) := by
        intro c hc2
        obtain ⟨x, hx, bb, hxb⟩ := (mem_kids _ _).1 (hk (Finset.mem_union_right _ hc2))
        refine (mem_kids _ _).2 ⟨x, ?_, bb, hxb⟩
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact absurd (hxb ▸ hc2) (ht0.1 x hx bb)
        · exact Or.inl hx
        · exact Or.inr hx
      have hc1 : coreOK (roots t) T1 (h1 0) := by
        intro x hx
        rcases hco x (Finset.mem_union_left _ hx) with hev | ⟨c, hc', bb, hxb⟩
        · left
          rcases hev with hR | hsx | ⟨y, hy, hyx⟩
          · exact Or.inl hR
          · refine Or.inr (Or.inl ?_)
            simp only [Finset.mem_union] at hsx ⊢
            rcases hsx with (h' | h') | h'
            · exact Or.inl h'
            · exact absurd h' (hS.2.1 x hx)
            · exact Or.inr h'
          · refine Or.inr (Or.inr ⟨y, ?_, hyx⟩)
            simp only [Finset.mem_union] at hy ⊢
            rcases hy with (h' | h') | h'
            · exact Or.inl h'
            · exact absurd (hyx ▸ hx) (hS.2.2 y h')
            · exact Or.inr h'
        · right
          rcases Finset.mem_union.1 hc' with h' | h'
          · exact ⟨c, h', bb, hxb⟩
          · exact absurd (hxb ▸ h') (ht0.1 x hx bb)
      have hc2 : coreOK (roots t) T2 (h2 0) := by
        intro x hx
        rcases hco x (Finset.mem_union_right _ hx) with hev | ⟨c, hc', bb, hxb⟩
        · left
          rcases hev with hR | hsx | ⟨y, hy, hyx⟩
          · exact Or.inl hR
          · refine Or.inr (Or.inl ?_)
            simp only [Finset.mem_union] at hsx ⊢
            rcases hsx with (h' | h') | h'
            · exact absurd h' (hS.2.2 x hx)
            · exact Or.inl h'
            · exact Or.inr h'
          · refine Or.inr (Or.inr ⟨y, ?_, hyx⟩)
            simp only [Finset.mem_union] at hy ⊢
            rcases hy with (h' | h') | h'
            · exact absurd (hyx ▸ hx) (hS.2.1 y h')
            · exact Or.inl h'
            · exact Or.inr h'
        · right
          rcases Finset.mem_union.1 hc' with h' | h'
          · exact absurd (hxb ▸ h') (ht0.2 x hx bb)
          · exact ⟨c, h', bb, hxb⟩
      have hsub : HSep n (h1 0) (h2 0) (Fin.tail h1) (Fin.tail h2) := by
        refine ⟨hall 0, fun i => hall i.succ, fun i hi => ?_, fun i j hij => ?_⟩
        · exact hpair 0 i.succ (by simp [hi])
        · exact hpair i.succ j.succ (by simp [hij])
      have ih' := ih (t + 1) (h1 0) (h2 0) (Fin.tail h1) (Fin.tail h2) hsub
      have e0 : HW q r F roots a b (n + 1) t (T1 ∪ T2) (fun i => h1 i ∪ h2 i) =
          (1 + a t) ^ ((T1 ∪ T2) ∩ roots t).card *
            ((1 + b t) ^ pairsOf (T1 ∪ T2 ∪ roots t) *
              ((F (t + 1) / (q * r t + F (t + 1))) ^ (h1 0 ∪ h2 0).card *
                HW q r F roots a b n (t + 1) (h1 0 ∪ h2 0)
                  (fun i => Fin.tail h1 i ∪ Fin.tail h2 i))) := by
        simp only [HW]
        rw [if_pos ⟨hk, hco⟩]
        rfl
      have e1 : HW q r F roots a b (n + 1) t T1 h1 =
          (1 + a t) ^ (T1 ∩ roots t).card *
            ((1 + b t) ^ pairsOf (T1 ∪ roots t) *
              ((F (t + 1) / (q * r t + F (t + 1))) ^ (h1 0).card *
                HW q r F roots a b n (t + 1) (h1 0) (Fin.tail h1))) := by
        simp only [HW]
        rw [if_pos ⟨hk1, hc1⟩]
      have e2 : HW q r F roots a b (n + 1) t T2 h2 =
          (1 + a t) ^ (T2 ∩ roots t).card *
            ((1 + b t) ^ pairsOf (T2 ∪ roots t) *
              ((F (t + 1) / (q * r t + F (t + 1))) ^ (h2 0).card *
                HW q r F roots a b n (t + 1) (h2 0) (Fin.tail h2))) := by
        simp only [HW]
        rw [if_pos ⟨hk2, hc2⟩]
      have hA : (0 : ℚ) ≤ 1 + a t := by linarith [ha t]
      have hB : (1 : ℚ) ≤ 1 + b t := by linarith [hb t]
      have hp : (0 : ℚ) ≤ F (t + 1) / (q * r t + F (t + 1)) :=
        div_nonneg (hr.hF _) (hr.hκ0 t)
      have hX1 := HW_nonneg hr roots ha hb n (t + 1) (h1 0) (Fin.tail h1)
      have hX2 := HW_nonneg hr roots ha hb n (t + 1) (h2 0) (Fin.tail h2)
      have hX := HW_nonneg hr roots ha hb n (t + 1) (h1 0 ∪ h2 0)
        (fun i => Fin.tail h1 i ∪ Fin.tail h2 i)
      have hPB : (1 + b t) ^ pairsOf (T1 ∪ T2 ∪ roots t) ≤
          (1 + b t) ^ (pairsOf (T1 ∪ roots t) + pairsOf (T2 ∪ roots t)) :=
        pow_le_pow_right₀ hB (pairsOf_union_le hS _)
      rw [e0, e1, e2, card_union_inter hS.1, Finset.card_union_of_disjoint (hall 0).1]
      have hin : (1 + b t) ^ pairsOf (T1 ∪ T2 ∪ roots t) *
            ((F (t + 1) / (q * r t + F (t + 1))) ^ ((h1 0).card + (h2 0).card) *
              HW q r F roots a b n (t + 1) (h1 0 ∪ h2 0)
                (fun i => Fin.tail h1 i ∪ Fin.tail h2 i)) ≤
          (1 + b t) ^ (pairsOf (T1 ∪ roots t) + pairsOf (T2 ∪ roots t)) *
            ((F (t + 1) / (q * r t + F (t + 1))) ^ ((h1 0).card + (h2 0).card) *
              (HW q r F roots a b n (t + 1) (h1 0) (Fin.tail h1) *
                HW q r F roots a b n (t + 1) (h2 0) (Fin.tail h2))) :=
        mul_le_mul hPB (mul_le_mul_of_nonneg_left ih' (pow_nonneg hp _))
          (mul_nonneg (pow_nonneg hp _) hX) (pow_nonneg (by linarith) _)
      calc (1 + a t) ^ ((T1 ∩ roots t).card + (T2 ∩ roots t).card) *
            ((1 + b t) ^ pairsOf (T1 ∪ T2 ∪ roots t) *
              ((F (t + 1) / (q * r t + F (t + 1))) ^ ((h1 0).card + (h2 0).card) *
                HW q r F roots a b n (t + 1) (h1 0 ∪ h2 0)
                  (fun i => Fin.tail h1 i ∪ Fin.tail h2 i)))
          ≤ (1 + a t) ^ ((T1 ∩ roots t).card + (T2 ∩ roots t).card) *
            ((1 + b t) ^ (pairsOf (T1 ∪ roots t) + pairsOf (T2 ∪ roots t)) *
              ((F (t + 1) / (q * r t + F (t + 1))) ^ ((h1 0).card + (h2 0).card) *
                (HW q r F roots a b n (t + 1) (h1 0) (Fin.tail h1) *
                  HW q r F roots a b n (t + 1) (h2 0) (Fin.tail h2)))) :=
            mul_le_mul_of_nonneg_left hin (pow_nonneg hA _)
        _ = _ := by rw [pow_add, pow_add, pow_add]; ring

/-- The empty history has weight one (no partner pair inside the roots). -/
theorem HW_empty (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (hR : ∀ t, pairsOf (roots t) = 0) :
    ∀ (n t : ℕ), HW q r F roots a b n t ∅ (fun _ => ∅) = 1 := by
  intro n
  induction n with
  | zero => intro t; simp [HW]
  | succ n ih =>
    intro t
    have htl : Fin.tail (fun _ : Fin (n + 1) => (∅ : Finset Site)) = fun _ => ∅ := rfl
    simp only [HW]
    rw [if_pos ⟨Finset.empty_subset _, fun x hx => absurd hx (Finset.notMem_empty x)⟩,
      htl, ih (t + 1)]
    simp [hR]

/-- Nodes of a history: (index of the date, site). -/
abbrev Nd (n : ℕ) := Fin n × Site

/-- Two nodes are linked: partners at one date, or parent and kid at consecutive dates. -/
def Lnk {n : ℕ} (u v : Nd n) : Prop :=
  (u.1 = v.1 ∧ (v.2 = sh u.2 ∨ u.2 = sh v.2)) ∨
  (u.1.val + 1 = v.1.val ∧ ∃ b : Bool, step u.2 b = v.2) ∨
  (v.1.val + 1 = u.1.val ∧ ∃ b : Bool, step v.2 b = u.2)

/-- Linked inside the history `h`. -/
def LnkIn {n : ℕ} (h : Fin n → Finset Site) (u v : Nd n) : Prop :=
  u.2 ∈ h u.1 ∧ v.2 ∈ h v.1 ∧ Lnk u v

/-- A connected history: some node reaches every node through nodes of the history. -/
def Conn {n : ℕ} (c : Fin n → Finset Site) : Prop :=
  ∃ v0 : Nd n, v0.2 ∈ c v0.1 ∧
    ∀ v : Nd n, v.2 ∈ c v.1 → Relation.ReflTransGen (LnkIn c) v0 v

/-- The component of `v0` in `h`, and the rest. -/
def compOf {n : ℕ} (h : Fin n → Finset Site) (v0 : Nd n) : Fin n → Finset Site :=
  fun i => (h i).filter fun x => Relation.ReflTransGen (LnkIn h) v0 (i, x)

def restOf {n : ℕ} (h : Fin n → Finset Site) (v0 : Nd n) : Fin n → Finset Site :=
  fun i => (h i).filter fun x => ¬ Relation.ReflTransGen (LnkIn h) v0 (i, x)

theorem compOf_union_restOf {n : ℕ} (h : Fin n → Finset Site) (v0 : Nd n) :
    (fun i => compOf h v0 i ∪ restOf h v0 i) = h := by
  funext i
  ext x
  simp only [compOf, restOf, Finset.mem_union, Finset.mem_filter]
  tauto

theorem mem_compOf {n : ℕ} (h : Fin n → Finset Site) (v0 v : Nd n) :
    v.2 ∈ compOf h v0 v.1 ↔ v.2 ∈ h v.1 ∧ Relation.ReflTransGen (LnkIn h) v0 v := by
  simp only [compOf, Finset.mem_filter]

theorem compOf_conn {n : ℕ} (h : Fin n → Finset Site) (v0 : Nd n) (h0 : v0.2 ∈ h v0.1) :
    Conn (compOf h v0) := by
  have key : ∀ v : Nd n, Relation.ReflTransGen (LnkIn h) v0 v →
      Relation.ReflTransGen (LnkIn (compOf h v0)) v0 v := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      exact ih.tail ⟨(mem_compOf h v0 _).2 ⟨hbc.1, hab⟩,
        (mem_compOf h v0 _).2 ⟨hbc.2.1, hab.tail hbc⟩, hbc.2.2⟩
  exact ⟨v0, (mem_compOf h v0 v0).2 ⟨h0, Relation.ReflTransGen.refl⟩,
    fun v hv => key v ((mem_compOf h v0 v).1 hv).2⟩

theorem compOf_sep {n : ℕ} (h : Fin n → Finset Site) (v0 : Nd n) :
    HSep n ∅ ∅ (compOf h v0) (restOf h v0) := by
  refine ⟨⟨Finset.disjoint_empty_left _, fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩,
    fun i => ⟨Finset.disjoint_filter.2 (fun x _ h1 h2 => h2 h1), ?_, ?_⟩,
    fun i _ => ⟨fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩,
    fun i j hij => ⟨?_, ?_⟩⟩
  · intro x hx hy
    simp only [compOf, restOf, Finset.mem_filter] at hx hy
    exact hy.2 (hx.2.tail ⟨hx.1, hy.1, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
  · intro x hx hy
    simp only [compOf, restOf, Finset.mem_filter] at hx hy
    exact hx.2 (hy.2.tail ⟨hy.1, hx.1, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
  · intro x hx bb hy
    simp only [compOf, restOf, Finset.mem_filter] at hx hy
    exact hy.2 (hx.2.tail ⟨hx.1, hy.1, Or.inr (Or.inl ⟨hij.symm, bb, rfl⟩)⟩)
  · intro x hx bb hy
    simp only [compOf, restOf, Finset.mem_filter] at hx hy
    exact hx.2 (hy.2.tail ⟨hy.1, hx.1, Or.inr (Or.inr ⟨hij.symm, bb, rfl⟩)⟩)

/-- The first component of a history (the history itself if it is empty) and the rest. -/
def cOf {n : ℕ} (h : Fin n → Finset Site) : Fin n → Finset Site :=
  if hne : ∃ v : Nd n, v.2 ∈ h v.1 then compOf h hne.choose else h

def rOf {n : ℕ} (h : Fin n → Finset Site) : Fin n → Finset Site :=
  if hne : ∃ v : Nd n, v.2 ∈ h v.1 then restOf h hne.choose else fun _ => ∅

theorem cOf_union_rOf {n : ℕ} (h : Fin n → Finset Site) :
    (fun i => cOf h i ∪ rOf h i) = h := by
  unfold cOf rOf
  by_cases hne : ∃ v : Nd n, v.2 ∈ h v.1
  · rw [dif_pos hne, dif_pos hne]
    exact compOf_union_restOf h _
  · rw [dif_neg hne, dif_neg hne]
    funext i
    simp

theorem exists_node {n : ℕ} {h : Fin n → Finset Site} (hne : h ≠ fun _ => ∅) :
    ∃ v : Nd n, v.2 ∈ h v.1 := by
  by_contra hcon
  apply hne
  funext i
  refine Finset.eq_empty_of_forall_notMem fun x hx => hcon ⟨(i, x), hx⟩

/-- **Assembly.**  `Z <= 1 + W * Z`, `W` the total weight of the connected histories. -/
theorem GC_le_one_add {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0) (n t : ℕ) :
    GC q r F roots a b n t ∅ ≤
      1 + (∑ c ∈ (Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c),
          HW q r F roots a b n t ∅ c) * GC q r F roots a b n t ∅ := by
  have hnn := HW_nonneg hr roots ha hb n t ∅
  have hstep : ∀ h : Fin n → Finset Site, h ≠ (fun _ => ∅) →
      Conn (cOf h) ∧ HW q r F roots a b n t ∅ h ≤
        HW q r F roots a b n t ∅ (cOf h) * HW q r F roots a b n t ∅ (rOf h) := by
    intro h hne
    have hex := exists_node hne
    have hc : cOf h = compOf h hex.choose := dif_pos hex
    have hrr : rOf h = restOf h hex.choose := dif_pos hex
    refine ⟨hc ▸ compOf_conn h _ hex.choose_spec, ?_⟩
    have hsp := HW_union_le hr roots ha hb n t ∅ ∅ (compOf h hex.choose)
      (restOf h hex.choose) (compOf_sep h _)
    rw [compOf_union_restOf, Finset.union_empty] at hsp
    rw [hc, hrr]
    exact hsp
  have hrest : ∑ h ∈ Finset.univ.erase (fun _ : Fin n => (∅ : Finset Site)),
        HW q r F roots a b n t ∅ h ≤
      (∑ c ∈ (Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c),
          HW q r F roots a b n t ∅ c) * ∑ h : Fin n → Finset Site, HW q r F roots a b n t ∅ h := by
    calc ∑ h ∈ Finset.univ.erase (fun _ : Fin n => (∅ : Finset Site)),
          HW q r F roots a b n t ∅ h
        ≤ ∑ h ∈ Finset.univ.erase (fun _ : Fin n => (∅ : Finset Site)),
            HW q r F roots a b n t ∅ (cOf h) * HW q r F roots a b n t ∅ (rOf h) :=
          Finset.sum_le_sum fun h hh => (hstep h (Finset.ne_of_mem_erase hh)).2
      _ = ∑ p ∈ (Finset.univ.erase (fun _ : Fin n => (∅ : Finset Site))).image
            (fun h => (cOf h, rOf h)),
            HW q r F roots a b n t ∅ p.1 * HW q r F roots a b n t ∅ p.2 := by
          rw [Finset.sum_image]
          intro h1 _ h2 _ he
          have e1 : cOf h1 = cOf h2 := congrArg Prod.fst he
          have e2 : rOf h1 = rOf h2 := congrArg Prod.snd he
          rw [← cOf_union_rOf h1, ← cOf_union_rOf h2, e1, e2]
      _ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)) ×ˢ
            (Finset.univ : Finset (Fin n → Finset Site)),
            HW q r F roots a b n t ∅ p.1 * HW q r F roots a b n t ∅ p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun p _ _ => mul_nonneg (hnn _) (hnn _))
          intro p hp
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hp
          exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (hstep h (Finset.ne_of_mem_erase hh)).1⟩, Finset.mem_univ _⟩
      _ = _ := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_product' _ _
            (fun c h => HW q r F roots a b n t ∅ c * HW q r F roots a b n t ∅ h)
  have hsplit : ∑ h : Fin n → Finset Site, HW q r F roots a b n t ∅ h =
      1 + ∑ h ∈ Finset.univ.erase (fun _ : Fin n => (∅ : Finset Site)),
        HW q r F roots a b n t ∅ h := by
    rw [← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ (fun _ : Fin n => (∅ : Finset Site))),
      HW_empty q r F roots a b hR n t]
  rw [GC_eq_sum]
  linarith

/-- Total weight of the connected histories at most `3/13` gives `GC <= 13/10`. -/
theorem GC_le_of_conn_sum {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0) (n t : ℕ)
    (hW : ∑ c ∈ (Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c),
        HW q r F roots a b n t ∅ c ≤ 3 / 13) :
    GC q r F roots a b n t ∅ ≤ 13 / 10 := by
  have h1 := GC_le_one_add hr roots ha hb hR n t
  have hZ := GC_nonneg hr roots ha hb n t ∅
  have h2 := mul_le_mul_of_nonneg_right hW hZ
  linarith

/-- The same with the connected histories split by any predicate (special / ordinary). -/
theorem GC_le_of_split {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0) (n t : ℕ)
    (Spec : (Fin n → Finset Site) → Prop) (ws wo : ℚ)
    (hs : ∑ c ∈ ((Finset.univ : Finset (Fin n → Finset Site)).filter
        (fun c => Conn c)).filter (fun c => Spec c), HW q r F roots a b n t ∅ c ≤ ws)
    (ho : ∑ c ∈ ((Finset.univ : Finset (Fin n → Finset Site)).filter
        (fun c => Conn c)).filter (fun c => ¬ Spec c), HW q r F roots a b n t ∅ c ≤ wo)
    (hsum : ws + wo ≤ 3 / 13) :
    GC q r F roots a b n t ∅ ≤ 13 / 10 := by
  refine GC_le_of_conn_sum hr roots ha hb hR n t ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun c => Spec c)]
  linarith

/-- At most one root per date: no partner pair inside the roots. -/
theorem pairsOf_roots_zero {R : Finset Site} (hR : R.card ≤ 1) : pairsOf R = 0 := by
  unfold pairsOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hsx
  have he : sh x = x := Finset.card_le_one.1 hR _ hsx _ hx
  have hv := congrArg Fin.val he
  simp only [sh] at hv
  have hlt := x.isLt
  omega

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
