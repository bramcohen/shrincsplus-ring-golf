/-! See docs/reduction/SignLogCapSearch2752.md, "Induction". The search
induction over an abstract capped engine: every root seek reaches a miss
within a fixed reserve, or an offer paid by the potential. The machine
supplies the five cut lemmas (leaf, descend, scan, root, and that the root
is internal). -/
set_option autoImplicit false

namespace Alias29.U2752.LogCap.Abstract

/-- An abstract capped engine: runs with (blocks, cycles), a cycle potential
Φ and a block potential Ψ, and the cut lemmas as fields. -/
structure Engine (S : Type) where
  Run : S → S → Nat → Nat → Prop
  trans : ∀ {s t u : S} {a b c d : Nat}, Run s t a b → Run t u c d → Run s u (a+c) (b+d)
  Φ : S → Nat
  Ψ : S → Nat
  Seek : Nat → S → Prop
  Ret : Nat → S → Prop
  Miss : S → Prop
  Offer : S → Prop
  Leaf : Nat → Prop
  Saved : Nat → S → Prop
  child : Nat → S → Nat
  height : Nat → Nat
  D : Nat
  K : Nat
  A : Nat
  M : Nat
  pos : 0 < D
  leaf : ∀ q s, q ≠ 1 → Seek q s → Leaf q →
    ∃ t b o, Run s t b o ∧
      ((Miss t ∧ o ≤ M ∧ b ≤ Ψ s) ∨
       (Ret (q/2) t ∧ o + D + K + Φ t ≤ Φ s ∧ b + Ψ t ≤ Ψ s))
  descend : ∀ q s, Seek q s → ¬ Leaf q → ¬ Saved q s →
    ∃ t o, Run s t 0 o ∧
      ((Miss t ∧ o ≤ M) ∨
       (o ≤ D ∧ Seek (child q s) t ∧ child q s / 2 = q ∧ child q s ≠ 1 ∧
        height (child q s) < height q ∧ Φ t = Φ s ∧ Ψ t = Ψ s))
  scan : ∀ q s c, q ≠ 1 → ((Seek q s ∧ ¬ Leaf q ∧ Saved q s ∧ c = 0) ∨ (Ret q s ∧ c = K)) →
    ∃ t b o, Run s t b o ∧
      ((Miss t ∧ o ≤ Φ s + c + M ∧ b ≤ Ψ s) ∨
       (Ret (q/2) t ∧ o + D + K + Φ t ≤ Φ s + c ∧ b + Ψ t ≤ Ψ s) ∨
       (Seek q t ∧ ¬ Saved q t ∧ o + Φ t ≤ Φ s + c ∧ b + Ψ t ≤ Ψ s))
  root : ∀ s c, ((Seek 1 s ∧ Saved 1 s ∧ c = A) ∨ (Ret 1 s ∧ c = K)) →
    ∃ t b o, Run s t b o ∧
      ((Miss t ∧ o ≤ Φ s + c + M ∧ b ≤ Ψ s) ∨
       (Offer t ∧ o + Φ t ≤ Φ s + c ∧ b + Ψ t ≤ Ψ s) ∨
       (Seek 1 t ∧ ¬ Saved 1 t ∧ o + Φ t ≤ Φ s + c ∧ b + Ψ t ≤ Ψ s))
  rootInner : ¬ Leaf 1
  top : ∀ q, height q ≤ height 1

variable {S : Type} (E : Engine S)

/-- What a nonroot frame q produces from s, with miss reserve B. -/
def Produced (q : Nat) (B : Nat) (s : S) : Prop :=
  ∃ t b o, E.Run s t b o ∧
    ((E.Miss t ∧ o ≤ E.Φ s + B ∧ b ≤ E.Ψ s) ∨
     (E.Ret (q/2) t ∧ o + E.D + E.K + E.Φ t ≤ E.Φ s ∧ b + E.Ψ t ≤ E.Ψ s))

/-- From a fresh seek at an internal frame, given that each child produces,
the frame produces. Strong induction on Φ. -/
theorem fresh (q : Nat) (B : Nat) (nonroot : q ≠ 1) (inner : ¬ E.Leaf q)
    (kids : ∀ q' s', q' / 2 = q → q' ≠ 1 → E.height q' < E.height q → E.Seek q' s' →
      Produced E q' B s') :
    ∀ n s, E.Φ s ≤ n → E.Seek q s → ¬ E.Saved q s →
      Produced E q (B + E.D + E.K + E.M) s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s hn seek fresh
  obtain ⟨t1, o1, r1, out1⟩ := E.descend q s seek inner fresh
  rcases out1 with ⟨miss, c1⟩ | ⟨c1, sk, par, nr, ht, eΦ, eΨ⟩
  · exact ⟨t1, 0, o1, r1, Or.inl ⟨miss, by omega, Nat.zero_le _⟩⟩
  obtain ⟨t2, b2, o2, r2, out2⟩ := kids _ t1 par nr ht sk
  rw [par] at out2
  rcases out2 with ⟨miss, c2, k2⟩ | ⟨ret, c2, k2⟩
  · exact ⟨t2, 0 + b2, o1 + o2, E.trans r1 r2, Or.inl ⟨miss, by omega, by omega⟩⟩
  obtain ⟨t3, b3, o3, r3, out3⟩ := E.scan q t2 E.K nonroot (Or.inr ⟨ret, rfl⟩)
  have r123 := E.trans (E.trans r1 r2) r3
  rcases out3 with ⟨miss, c3, k3⟩ | ⟨up, c3, k3⟩ | ⟨sk3, fr3, c3, k3⟩
  · exact ⟨t3, _, _, r123, Or.inl ⟨miss, by omega, by omega⟩⟩
  · exact ⟨t3, _, _, r123, Or.inr ⟨up, by omega, by omega⟩⟩
  · have D := E.pos
    obtain ⟨t4, b4, o4, r4, out4⟩ :=
      ih (E.Φ t3) (by omega) t3 (Nat.le_refl _) sk3 fr3
    refine ⟨t4, _, _, E.trans r123 r4, ?_⟩
    rcases out4 with ⟨miss, c4, k4⟩ | ⟨up, c4, k4⟩
    · exact Or.inl ⟨miss, by omega, by omega⟩
    · exact Or.inr ⟨up, by omega, by omega⟩

/-- The reserve a miss needs from a frame of height h. -/
def reserve (h : Nat) : Nat := (h + 1) * (E.D + E.K + E.M)

theorem produce : ∀ h q s, E.height q ≤ h → q ≠ 1 → E.Seek q s →
    Produced E q (reserve E h) s := by
  intro h
  induction h with
  | zero =>
    intro q s hq nonroot seek
    by_cases lf : E.Leaf q
    · obtain ⟨t, b, o, r, out⟩ := E.leaf q s nonroot seek lf
      refine ⟨t, b, o, r, ?_⟩
      rcases out with ⟨miss, c, k⟩ | ⟨up, c, k⟩
      · exact Or.inl ⟨miss, by unfold reserve; omega, k⟩
      · exact Or.inr ⟨up, c, k⟩
    · have go : ∀ s, E.Seek q s → ¬ E.Saved q s → Produced E q (0 + E.D + E.K + E.M) s :=
        fun s sk fr => fresh E q 0 nonroot lf (fun q' s' _ _ ht _ => absurd ht (by omega))
          (E.Φ s) s (Nat.le_refl _) sk fr
      have bound : 0 + E.D + E.K + E.M = reserve E 0 := by unfold reserve; omega
      rw [bound] at go
      by_cases sv : E.Saved q s
      · obtain ⟨t, b, o, r, out⟩ := E.scan q s 0 nonroot (Or.inl ⟨seek, lf, sv, rfl⟩)
        rcases out with ⟨miss, c, k⟩ | ⟨up, c, k⟩ | ⟨sk, fr, c, k⟩
        · exact ⟨t, b, o, r, Or.inl ⟨miss, by unfold reserve; omega, k⟩⟩
        · exact ⟨t, b, o, r, Or.inr ⟨up, by omega, k⟩⟩
        · obtain ⟨t', b', o', r', out'⟩ := go t sk fr
          refine ⟨t', _, _, E.trans r r', ?_⟩
          rcases out' with ⟨miss, c', k'⟩ | ⟨up, c', k'⟩
          · exact Or.inl ⟨miss, by omega, by omega⟩
          · exact Or.inr ⟨up, by omega, by omega⟩
      · exact go s seek sv
  | succ h ih =>
    intro q s hq nonroot seek
    by_cases lf : E.Leaf q
    · obtain ⟨t, b, o, r, out⟩ := E.leaf q s nonroot seek lf
      refine ⟨t, b, o, r, ?_⟩
      rcases out with ⟨miss, c, k⟩ | ⟨up, c, k⟩
      · exact Or.inl ⟨miss, by unfold reserve; rw [Nat.succ_mul (h+1)]; omega, k⟩
      · exact Or.inr ⟨up, c, k⟩
    · have go : ∀ s, E.Seek q s → ¬ E.Saved q s →
          Produced E q (reserve E h + E.D + E.K + E.M) s :=
        fun s sk fr => fresh E q (reserve E h) nonroot lf
          (fun q' s' _ nr ht sk' => ih q' s' (by omega) nr sk') (E.Φ s) s (Nat.le_refl _) sk fr
      have bound : reserve E h + E.D + E.K + E.M = reserve E (h+1) := by
        unfold reserve; rw [Nat.succ_mul (h+1)]; omega
      rw [bound] at go
      by_cases sv : E.Saved q s
      · obtain ⟨t, b, o, r, out⟩ := E.scan q s 0 nonroot (Or.inl ⟨seek, lf, sv, rfl⟩)
        rcases out with ⟨miss, c, k⟩ | ⟨up, c, k⟩ | ⟨sk, fr, c, k⟩
        · exact ⟨t, b, o, r, Or.inl ⟨miss, by unfold reserve; rw [Nat.succ_mul (h+1)]; omega, k⟩⟩
        · exact ⟨t, b, o, r, Or.inr ⟨up, by omega, k⟩⟩
        · obtain ⟨t', b', o', r', out'⟩ := go t sk fr
          refine ⟨t', _, _, E.trans r r', ?_⟩
          rcases out' with ⟨miss, c', k'⟩ | ⟨up, c', k'⟩
          · exact Or.inl ⟨miss, by omega, by omega⟩
          · exact Or.inr ⟨up, by omega, by omega⟩
      · exact go s seek sv

/-- What the root reaches from a seek: a miss within the reserve, or an
offer paid by the potential (plus A at a resumed cursor). -/
def Reached (B c : Nat) (s : S) : Prop :=
  ∃ t b o, E.Run s t b o ∧
    ((E.Miss t ∧ o ≤ E.Φ s + c + B ∧ b ≤ E.Ψ s) ∨
     (E.Offer t ∧ o + E.Φ t ≤ E.Φ s + c ∧ b + E.Ψ t ≤ E.Ψ s))

theorem root_fresh :
    ∀ n s, E.Φ s ≤ n → E.Seek 1 s → ¬ E.Saved 1 s →
      Reached E (reserve E (E.height 1) + E.D + E.K + E.M) 0 s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s hn seek fresh
  obtain ⟨t1, o1, r1, out1⟩ := E.descend 1 s seek E.rootInner fresh
  rcases out1 with ⟨miss, c1⟩ | ⟨c1, sk, par, nr, ht, eΦ, eΨ⟩
  · exact ⟨t1, 0, o1, r1, Or.inl ⟨miss, by omega, Nat.zero_le _⟩⟩
  obtain ⟨t2, b2, o2, r2, out2⟩ := produce E (E.height 1) _ t1 (by omega) nr sk
  rw [par] at out2
  rcases out2 with ⟨miss, c2, k2⟩ | ⟨ret, c2, k2⟩
  · exact ⟨t2, 0 + b2, o1 + o2, E.trans r1 r2, Or.inl ⟨miss, by omega, by omega⟩⟩
  obtain ⟨t3, b3, o3, r3, out3⟩ := E.root t2 E.K (Or.inr ⟨ret, rfl⟩)
  have r123 := E.trans (E.trans r1 r2) r3
  rcases out3 with ⟨miss, c3, k3⟩ | ⟨off, c3, k3⟩ | ⟨sk3, fr3, c3, k3⟩
  · exact ⟨t3, _, _, r123, Or.inl ⟨miss, by omega, by omega⟩⟩
  · exact ⟨t3, _, _, r123, Or.inr ⟨off, by omega, by omega⟩⟩
  · have D := E.pos
    obtain ⟨t4, b4, o4, r4, out4⟩ := ih (E.Φ t3) (by omega) t3 (Nat.le_refl _) sk3 fr3
    refine ⟨t4, _, _, E.trans r123 r4, ?_⟩
    rcases out4 with ⟨miss, c4, k4⟩ | ⟨off, c4, k4⟩
    · exact Or.inl ⟨miss, by omega, by omega⟩
    · exact Or.inr ⟨off, by omega, by omega⟩

/-- Every root seek reaches a miss or an offer; a resumed cursor may spend A. -/
theorem reach (s : S) (seek : E.Seek 1 s) :
    Reached E (reserve E (E.height 1) + E.D + E.K + E.M) E.A s := by
  by_cases sv : E.Saved 1 s
  · obtain ⟨t, b, o, r, out⟩ := E.root s E.A (Or.inl ⟨seek, sv, rfl⟩)
    rcases out with ⟨miss, c, k⟩ | ⟨off, c, k⟩ | ⟨sk, fr, c, k⟩
    · exact ⟨t, b, o, r, Or.inl ⟨miss, by omega, k⟩⟩
    · exact ⟨t, b, o, r, Or.inr ⟨off, c, k⟩⟩
    · obtain ⟨t', b', o', r', out'⟩ := root_fresh E (E.Φ t) t (Nat.le_refl _) sk fr
      refine ⟨t', _, _, E.trans r r', ?_⟩
      rcases out' with ⟨miss, c', k'⟩ | ⟨off, c', k'⟩
      · exact Or.inl ⟨miss, by omega, by omega⟩
      · exact Or.inr ⟨off, by omega, by omega⟩
  · obtain ⟨t, b, o, r, out⟩ := root_fresh E (E.Φ s) s (Nat.le_refl _) seek sv
    refine ⟨t, b, o, r, ?_⟩
    rcases out with ⟨miss, c, k⟩ | ⟨off, c, k⟩
    · exact Or.inl ⟨miss, by omega, k⟩
    · exact Or.inr ⟨off, by omega, k⟩


/-- The reserve of a whole search. -/
def total : Nat := reserve E (E.height 1) + E.D + E.K + E.M

/-- From a return into any frame, the search climbs to the root and reaches
a miss or an offer, with the record's share K still unspent. -/
theorem climb : ∀ n q s, q ≤ n → 1 ≤ q → E.Ret q s → Reached E (total E) E.K s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro q s hq one ret
  by_cases r : q = 1
  · subst r
    obtain ⟨t, b, o, run, out⟩ := E.root s E.K (Or.inr ⟨ret, rfl⟩)
    rcases out with ⟨miss, c, k⟩ | ⟨off, c, k⟩ | ⟨sk, fr, c, k⟩
    · exact ⟨t, b, o, run, Or.inl ⟨miss, by unfold total; omega, k⟩⟩
    · exact ⟨t, b, o, run, Or.inr ⟨off, c, k⟩⟩
    · obtain ⟨t', b', o', r', out'⟩ := root_fresh E (E.Φ t) t (Nat.le_refl _) sk fr
      refine ⟨t', _, _, E.trans run r', ?_⟩
      rcases out' with ⟨miss, c', k'⟩ | ⟨off, c', k'⟩
      · exact Or.inl ⟨miss, by unfold total at *; omega, by omega⟩
      · exact Or.inr ⟨off, by omega, by omega⟩
  have up : q / 2 < q := Nat.div_lt_self (by omega) (by decide)
  have up1 : 1 ≤ q / 2 := by omega
  obtain ⟨t, b, o, run, out⟩ := E.scan q s E.K r (Or.inr ⟨ret, rfl⟩)
  rcases out with ⟨miss, c, k⟩ | ⟨par, c, k⟩ | ⟨sk, fr, c, k⟩
  · exact ⟨t, b, o, run, Or.inl ⟨miss, by unfold total; omega, k⟩⟩
  · obtain ⟨t', b', o', r', out'⟩ := ih (q/2) (by omega) (q/2) t (Nat.le_refl _) up1 par
    refine ⟨t', _, _, E.trans run r', ?_⟩
    rcases out' with ⟨miss, c', k'⟩ | ⟨off, c', k'⟩
    · exact Or.inl ⟨miss, by omega, by omega⟩
    · exact Or.inr ⟨off, by omega, by omega⟩
  · obtain ⟨t1, b1, o1, r1, out1⟩ := produce E (E.height 1) q t (E.top q) r sk
    rcases out1 with ⟨miss, c1, k1⟩ | ⟨par, c1, k1⟩
    · exact ⟨t1, _, _, E.trans run r1, Or.inl ⟨miss, by unfold total; omega, by omega⟩⟩
    obtain ⟨t', b', o', r', out'⟩ := ih (q/2) (by omega) (q/2) t1 (Nat.le_refl _) up1 par
    refine ⟨t', _, _, E.trans (E.trans run r1) r', ?_⟩
    rcases out' with ⟨miss, c', k'⟩ | ⟨off, c', k'⟩
    · exact Or.inl ⟨miss, by omega, by omega⟩
    · exact Or.inr ⟨off, by omega, by omega⟩

/-- A start that runs to a miss, or to a return into some frame with K paid,
reaches a miss or an offer. -/
theorem launch {Start : S → Prop} {c : Nat}
    (start : ∀ s, Start s → ∃ t b o, E.Run s t b o ∧
      ((E.Miss t ∧ o ≤ E.Φ s + c + total E ∧ b ≤ E.Ψ s) ∨
       (∃ q, 1 ≤ q ∧ E.Ret q t ∧ o + E.K + E.Φ t ≤ E.Φ s + c ∧ b + E.Ψ t ≤ E.Ψ s)))
    (s : S) (st : Start s) : Reached E (total E) c s := by
  obtain ⟨t, b, o, run, out⟩ := start s st
  rcases out with ⟨miss, h, k⟩ | ⟨q, one, ret, h, k⟩
  · exact ⟨t, b, o, run, Or.inl ⟨miss, h, k⟩⟩
  obtain ⟨t', b', o', r', out'⟩ := climb E q q t (Nat.le_refl _) one ret
  refine ⟨t', _, _, E.trans run r', ?_⟩
  rcases out' with ⟨miss, h', k'⟩ | ⟨off, h', k'⟩
  · exact Or.inl ⟨miss, by omega, by omega⟩
  · exact Or.inr ⟨off, by omega, by omega⟩

#print axioms produce
#print axioms climb
#print axioms launch
#print axioms reach

end Alias29.U2752.LogCap.Abstract
