import Top2752ScanSwap
import Top2752ScanTapeCalls

/-!
# Three named inputs of the first pass on the swap tape

Statement and proofs; built by the lead before landing.

New module. For the tape `tau D ω` of `Top2752ScanSwap` (`ω : Omega (Rest D)`), three of the
inputs of `Top2752ScanTape(Calls).firstPass_reads`:

* `labTape_tau`: `LabTape (tau D ω) 1 tree (experiment.tape ω.1)`, for every `ω`: every list of
  the experiment's tape holds the low 120 bits of the tape entries modulo the join's modulus
  (`Child.ordered` keeps the order: left list first).
* `rich_tau`: off `Exceptional`, `Rich (tau D ω)`: no site is short, so every join has at least
  its cap of agreeing pairs over the full lists.
* `noTwins_tau`: off `Exceptional`, `NoTwins (tau D ω)`: no site is tied, so the entries of each
  node have distinct values.

`Fed` is not here.
-/

namespace Uniform2752.Top.Allowance
open Trees TreeCost RootRead Finset ShrincsGolf ShrincsGolfCandidate.Match
open Alias29.U2752.Top (capAt)
open Alias29.U2752.Top.Tape (E found Rich NoTwins LabTape Labels found_length child_caps)
open Alias29.Images.FieldTree (merkleNodeOf merkleNodeOf_toNat)
set_option autoImplicit false
noncomputable section

theorem E_low (τ : ℕ → ℕ → BitVec 256) (c k : ℕ) :
    (E τ c k).toNat % 2 ^ 120 = (τ c k).toNat % 2 ^ 120 := by
  unfold E
  rw [merkleNodeOf_toNat, Nat.add_mul_mod_self_right]
  simp [BitVec.extractLsb'_toNat]

variable (D : Finset Query)

theorem tau_lab (ω : Omega (Rest D)) (s : Sub tree) :
    (tau D ω (lab tree 1 s).1 (lab tree 1 s).2).toNat % 2 ^ 120 =
      (coordExp (ω.1, ω.2.1) s).val := by
  rw [← labOut_fst s, ← labOut_snd s, show labOut s = labPos s from rfl, tau_low,
    Equiv.symm_apply_apply]

/-! ### Labels -/

theorem sample_join_tape {m C T : ℕ} {p q : Shape} (hm : 0 < m) (ω : (sample (.join m C T p q)).Ω) :
    (sample (.join m C T p q)).tape ω =
      (labels C hm (cast (sample_join_Ω hm) ω).1, (sample p).tape (cast (sample_join_Ω hm) ω).2.1,
        (sample q).tape (cast (sample_join_Ω hm) ω).2.2) := by
  have key : ∀ (s : Sample (.join m C T p q)),
      s = pair m C T (labels C hm) (sample p) (sample q) →
      ∀ (h' : s.Ω = ((Fin (C + C) → Fin (2 ^ 120)) × (sample p).Ω × (sample q).Ω)) (ω : s.Ω),
        s.tape ω = (labels C hm (cast h' ω).1, (sample p).tape (cast h' ω).2.1,
          (sample q).tape (cast h' ω).2.2) := by
    intro s e
    subst e
    intro h' ω
    rfl
  exact key _ (by rw [sample, dif_pos hm]) _ ω

theorem labels_fst {m : ℕ} (C : ℕ) (hm : 0 < m) (h : Fin (C + C) → Fin (2 ^ 120))
    (a : Fin ((C + C + 1) / 2)) :
    ((labels C hm h).1 a).val = (h ⟨a.val, by omega⟩).val % m := rfl

theorem labels_snd {m : ℕ} (C : ℕ) (hm : 0 < m) (h : Fin (C + C) → Fin (2 ^ 120))
    (b : Fin ((C + C) / 2)) :
    ((labels C hm h).2 b).val = (h ⟨C + b.val, by omega⟩).val % m := rfl

/-- `p` at heap node `j`: each join's modulus and child widths are those of the heap. -/
def fitsM : Shape → ℕ → Bool
  | .leaf _, _ => true
  | .join m C _ a b, j =>
    decide (m = Alias29.U2752.Top.modulus j ∧ capAt (2 * j) = C ∧ capAt (2 * j + 1) = C) &&
      fitsM a (2 * j) && fitsM b (2 * j + 1)

set_option maxRecDepth 16000 in
theorem fitsM_tree : fitsM tree 1 = true := by decide +kernel

theorem fitsM_join {m C T : ℕ} {a b : Shape} {j : ℕ} (h : fitsM (.join m C T a b) j = true) :
    (m = Alias29.U2752.Top.modulus j ∧ capAt (2 * j) = C ∧ capAt (2 * j + 1) = C) ∧
      fitsM a (2 * j) = true ∧ fitsM b (2 * j + 1) = true := by
  simp only [fitsM, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A subtree whose coordinates are the tape's low bits has a labelled tape. -/
theorem labTape_sub (τ : ℕ → ℕ → BitVec 256) : ∀ (p : Shape) (j : ℕ) (hv : p.valid = true),
    fitsM p j = true → ∀ ω : (sample p).Ω,
    (∀ s : Sub p, (τ (lab p j s).1 (lab p j s).2).toNat % 2 ^ 120 = (coord p hv ω s).val) →
      LabTape τ j p ((sample p).tape ω)
  | .leaf _, _, _, _, _, _ => trivial
  | .join m C T a b, j, hv, hf, ω, H => by
    obtain ⟨⟨hm, ha, hb⟩, fa, fb⟩ := fitsM_join hf
    have hpos := (valid_join hv).1
    rw [sample_join_tape hpos ω]
    refine ⟨⟨hm, by rw [ha]; omega, by rw [hb]; omega, ?_, ?_⟩,
      labTape_sub τ a (2 * j) (valid_join hv).2.1 fa _ fun s => H (.inr (.inl s)),
      labTape_sub τ b (2 * j + 1) (valid_join hv).2.2 fb _ fun s => H (.inr (.inr s))⟩
    · intro x
      rw [labels_fst, E_low]
      have := H (.inl (.inl ⟨x.val, by omega⟩))
      change (τ (2 * j) x.val).toNat % 2 ^ 120 =
        ((cast (sample_join_Ω (valid_join hv).1) ω).1 ⟨x.val, by omega⟩).val at this
      rw [this]
    · intro x
      rw [labels_snd, E_low]
      have := H (.inl (.inr ⟨x.val, by omega⟩))
      change (τ (2 * j + 1) x.val).toNat % 2 ^ 120 =
        ((cast (sample_join_Ω (valid_join hv).1) ω).1 ⟨C + x.val, by omega⟩).val at this
      rw [this]

/-- The experiment's tape is labelled by the swap tape. -/
theorem labTape_tau (ω : Omega (Rest D)) :
    LabTape (tau D ω) 1 tree (experiment.tape ω.1) := by
  obtain ⟨-, fw, fe⟩ := fitsM_join fitsM_tree
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩,
    labTape_sub (tau D ω) westShape 2 west_valid fw ω.1.2.1 fun s => tau_lab D ω (.inr (.inl s)),
    labTape_sub (tau D ω) eastShape 3 east_valid fe ω.1.2.2 fun s => tau_lab D ω (.inr (.inr s))⟩
  · intro x
    rw [E_low]
    have := tau_lab D ω (.inl (.inl x))
    change (tau D ω 2 x.val).toNat % 2 ^ 120 =
      (rootValues (ω.1.1, ω.2.1) (finSumFinEquiv (.inl x))).val at this
    rw [this]
    show (ω.1.1.1 x).val = (rootValues (ω.1.1, ω.2.1) (finSumFinEquiv (.inl x))).val % 2 ^ 19
    rw [rootValues_mod]
    show (ω.1.1.1 x).val = (Sum.elim ω.1.1.1 ω.1.1.2 (finSumFinEquiv.symm (finSumFinEquiv (.inl x)))).val
    rw [Equiv.symm_apply_apply]
    rfl
  · intro x
    rw [E_low]
    have := tau_lab D ω (.inl (.inr x))
    change (tau D ω 3 x.val).toNat % 2 ^ 120 =
      (rootValues (ω.1.1, ω.2.1) (finSumFinEquiv (.inr x))).val at this
    rw [this]
    show (ω.1.1.2 x).val = (rootValues (ω.1.1, ω.2.1) (finSumFinEquiv (.inr x))).val % 2 ^ 19
    rw [rootValues_mod]
    show (ω.1.1.2 x).val = (Sum.elim ω.1.1.1 ω.1.1.2 (finSumFinEquiv.symm (finSumFinEquiv (.inr x)))).val
    rw [Equiv.symm_apply_apply]
    rfl

/-! ### The draws as `mkDraw` -/

theorem draws_mk (R : Type) [Fintype R] [Nonempty R] (i : Site) :
    ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P)
      (e : Omega R ≃ P × (Fin ((spec i).child + (spec i).child) → Fin (2 ^ 120))),
      draws R i = @mkDraw (Omega R) i P _ _ e := by
  by_cases h : i.val = 0
  · have := sample_nonempty westShape west_valid
    have := sample_nonempty eastShape east_valid
    exact ⟨_, _, inferInstance, _, draws_root R i h⟩
  · have := (expCut (heapPath (i.val + 1)) (heapPath_ne (by omega))).ne
    exact ⟨_, _, inferInstance, _, draws_low R i h⟩

theorem e_left {i : Site} {P : Type} [Fintype P] [Nonempty P]
    {e : Omega (Rest D) ≃ P × (Fin ((spec i).child + (spec i).child) → Fin (2 ^ 120))}
    (hd : draws (Rest D) i = mkDraw i P e) (ω : Omega (Rest D)) (k : Fin (spec i).child) :
    ((e ω).2 (Fin.castAdd _ k)).val = (tau D ω (2 * (i.val + 1)) k.val).toNat % 2 ^ 120 := by
  have h1 := tau_draw_left D i ω k
  rw [draw_val_congr hd] at h1
  exact h1

theorem e_right {i : Site} {P : Type} [Fintype P] [Nonempty P]
    {e : Omega (Rest D) ≃ P × (Fin ((spec i).child + (spec i).child) → Fin (2 ^ 120))}
    (hd : draws (Rest D) i = mkDraw i P e) (ω : Omega (Rest D)) (k : Fin (spec i).child) :
    ((e ω).2 (Fin.natAdd _ k)).val = (tau D ω (2 * (i.val + 1) + 1) k.val).toNat % 2 ^ 120 := by
  have h1 := tau_draw_right D i ω k
  rw [draw_val_congr hd] at h1
  exact h1

theorem card_left (C : ℕ) : C ≤ #(univ.filter fun a : Fin (C + C) => a.val < C) := by
  have := card_le_card_of_injOn (s := (univ : Finset (Fin C)))
    (t := univ.filter fun a : Fin (C + C) => a.val < C) (fun k => Fin.castAdd C k)
    (fun k _ => by simp) (fun a _ b _ h => Fin.castAdd_injective _ _ h)
  simpa using this

theorem card_right (C : ℕ) : C ≤ #(univ.filter fun a : Fin (C + C) => C ≤ a.val) := by
  have := card_le_card_of_injOn (s := (univ : Finset (Fin C)))
    (t := univ.filter fun a : Fin (C + C) => C ≤ a.val) (fun k => Fin.natAdd C k)
    (fun k _ => by simp) (fun a _ b _ h => Fin.natAdd_injective _ _ h)
  simpa using this

theorem target_le_of_not_short {Ω : Type} (i : Site) (P : Type) [Fintype P] [Nonempty P]
    (e : Ω ≃ P × (Fin ((spec i).child + (spec i).child) → Fin (2 ^ 120))) (ω : Ω)
    (h : ¬ (mkDraw i P e).short ω) :
    (spec i).target ≤ cntU (Uniform2752.Top.residue (Uniform2752.Top.schedule i).1.1) univ
      (univ.filter fun a : Fin ((spec i).child + (spec i).child) => a.val < (spec i).child)
      (univ.filter fun a : Fin ((spec i).child + (spec i).child) => (spec i).child ≤ a.val)
      (fun x => (e ω).2 x) := by
  by_contra hlt
  push_neg at hlt
  apply h
  refine ⟨?_, card_left _, card_right _, hlt⟩
  show Disjoint (univ.filter fun a : Fin ((spec i).child + (spec i).child) => a.val < (spec i).child)
    (univ.filter fun a : Fin ((spec i).child + (spec i).child) => (spec i).child ≤ a.val)
  rw [disjoint_filter]
  intro a _ h1 h2
  exact absurd h2 (by show ¬ ((spec i).child ≤ a.val); omega)

/-! ### Rich -/

theorem capAt_join {j : ℕ} (h1 : 1 ≤ j) (h2 : j < 412) :
    capAt j = (spec ⟨j - 1, by omega⟩).target := by
  unfold capAt Uniform2752.Top.cap spec
  rw [if_pos h2]
  congr 2
  simp only
  omega

/-- Off `Exceptional`, every join has its cap of agreeing pairs on the swap tape. -/
theorem rich_tau (ω : Omega (Rest D)) (hg : good (Rest D) ω) : Rich (tau D ω) := by
  intro j h1 h2
  set i : Site := ⟨j - 1, by omega⟩ with hi
  have hj : i.val + 1 = j := by simp [hi]; omega
  have hns : ¬ (draws (Rest D) i).short ω := fun hs => hg (Or.inl ⟨i, hs⟩)
  obtain ⟨P, _, _, e, hd⟩ := draws_mk (Rest D) i
  rw [hd] at hns
  have ht := target_le_of_not_short i P e ω hns
  obtain ⟨hmpos, -, hcl, hcr⟩ := Uniform2752.Top.schedule i
  rw [hj] at hcl hcr
  have hcl' : capAt (2 * j) = (spec i).child := hcl
  have hcr' : capAt (2 * j + 1) = (spec i).child := hcr
  have hmj : Alias29.U2752.Top.modulus j = (spec i).modulus := by
    unfold Alias29.U2752.Top.modulus spec; rw [hj]
  let f : Fin (capAt (2 * j)) → Fin (Alias29.U2752.Top.modulus j) := fun a =>
    ⟨(E (tau D ω) (2 * j) a).toNat % 2 ^ 120 % Alias29.U2752.Top.modulus j,
      Nat.mod_lt _ (by rw [hmj]; exact hmpos.1)⟩
  let g : Fin (capAt (2 * j + 1)) → Fin (Alias29.U2752.Top.modulus j) := fun b =>
    ⟨(E (tau D ω) (2 * j + 1) b).toNat % 2 ^ 120 % Alias29.U2752.Top.modulus j,
      Nat.mod_lt _ (by rw [hmj]; exact hmpos.1)⟩
  have hL : Labels (tau D ω) j f g := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  rw [found_length hL (child_caps h1 h2) _ le_rfl, capAt_join h1 h2]
  refine ht.trans ?_
  -- the twin-free matched pairs of the draw are among the label-equal pairs
  let S : Finset (ℕ × ℕ) := (range (spec i).child ×ˢ range (spec i).child).filter fun q =>
    (tau D ω (2 * j) q.1).toNat % 2 ^ 120 % (spec i).modulus = (tau D ω (2 * j + 1) q.2).toNat % 2 ^ 120 % (spec i).modulus
  have step1 : cntU (Uniform2752.Top.residue (Uniform2752.Top.schedule i).1.1) univ
      (univ.filter fun a : Fin ((spec i).child + (spec i).child) => a.val < (spec i).child) (univ.filter fun a : Fin ((spec i).child + (spec i).child) => (spec i).child ≤ a.val)
      (fun x => (e ω).2 x) ≤ #S := by
    unfold cntU
    refine card_le_card_of_injOn (fun p => (p.1.val, p.2.val - (spec i).child)) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_univ, true_and] at hp
      obtain ⟨⟨l, r⟩, -, -, eq⟩ := hp
      have v1 := e_left D hd ω ⟨p.1.val, l⟩
      have v2 := e_right D hd ω ⟨p.2.val - (spec i).child, by omega⟩
      rw [hj] at v1 v2
      have q1 : (Fin.castAdd (spec i).child ⟨p.1.val, l⟩ : Fin ((spec i).child + (spec i).child)) = p.1 := Fin.ext rfl
      have q2 : (Fin.natAdd (spec i).child ⟨p.2.val - (spec i).child, by omega⟩ : Fin ((spec i).child + (spec i).child)) = p.2 := Fin.ext (by
        simp only [Fin.natAdd]; omega)
      rw [q1] at v1
      rw [q2] at v2
      have eq' := congrArg Fin.val eq
      simp only [Uniform2752.Top.residue] at eq'
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_range, S]
      refine ⟨⟨l, by omega⟩, ?_⟩
      rw [← v1, ← v2]
      exact eq'
    · intro p hp p' hp' e'
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_univ, true_and] at hp hp'
      simp only [Prod.mk.injEq] at e'
      exact Prod.ext (Fin.ext e'.1) (Fin.ext (by omega))
  refine step1.trans ?_
  -- the label-equal pairs are those counted by `Pair.cntP`
  unfold Pair.cntP
  rw [← card_image_of_injective _ (show Function.Injective
    (fun p : Fin (capAt (2 * j)) × Fin (capAt (2 * j + 1)) => (p.1.val, p.2.val)) from
      fun p p' e' => Prod.ext (Fin.ext (congrArg Prod.fst e')) (Fin.ext (congrArg Prod.snd e')))]
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_product, mem_range, S] at hq
  obtain ⟨⟨l, r⟩, eq⟩ := hq
  rw [mem_image]
  refine ⟨(⟨q.1, by omega⟩, ⟨q.2, by omega⟩), ?_, rfl⟩
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  apply Fin.ext
  show (E (tau D ω) (2 * j) q.1).toNat % 2 ^ 120 % Alias29.U2752.Top.modulus j =
    (E (tau D ω) (2 * j + 1) q.2).toNat % 2 ^ 120 % Alias29.U2752.Top.modulus j
  rw [E_low, E_low, hmj]
  exact eq

/-! ### No twins -/

/-- Off `Exceptional`, the entries of every node have distinct values on the swap tape. -/
theorem noTwins_tau (ω : Omega (Rest D)) (hg : good (Rest D) ω) : NoTwins (tau D ω) := by
  intro c h1 h2 a b ha hb he
  by_cases hc1 : c = 1
  · subst hc1
    have : capAt 1 = 1 := by decide
    omega
  have hlow : (tau D ω c a).toNat % 2 ^ 120 = (tau D ω c b).toNat % 2 ^ 120 := by
    rw [← E_low, ← E_low, he]
  set i : Site := ⟨c / 2 - 1, by omega⟩ with hi
  have hnt : ¬ (draws (Rest D) i).tied ω := fun ht => hg (Or.inr ⟨i, ht⟩)
  obtain ⟨P, _, _, e, hd⟩ := draws_mk (Rest D) i
  rw [hd] at hnt
  obtain ⟨-, -, hcl, hcr⟩ := Uniform2752.Top.schedule i
  by_contra hab
  apply hnt
  have hj : i.val + 1 = c / 2 := by simp [hi]; omega
  rcases Nat.mod_two_eq_zero_or_one c with hp | hp
  · have hc : c = 2 * (i.val + 1) := by omega
    rw [hc] at ha hb hlow
    have ha' : a < (spec i).child := by rw [← hcl]; exact ha
    have hb' : b < (spec i).child := by rw [← hcl]; exact hb
    have v1 := e_left D hd ω ⟨a, ha'⟩
    have v2 := e_left D hd ω ⟨b, hb'⟩
    refine ⟨(Fin.castAdd _ ⟨a, ha'⟩, Fin.castAdd _ ⟨b, hb'⟩), ?_, Fin.ext ?_⟩
    · rw [mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, fun e' => hab ?_⟩
      simpa using congrArg Fin.val e'
    · show ((e ω).2 (Fin.castAdd _ ⟨a, ha'⟩)).val = ((e ω).2 (Fin.castAdd _ ⟨b, hb'⟩)).val
      rw [v1, v2]
      exact hlow
  · have hc : c = 2 * (i.val + 1) + 1 := by omega
    rw [hc] at ha hb hlow
    have ha' : a < (spec i).child := by rw [← hcr]; exact ha
    have hb' : b < (spec i).child := by rw [← hcr]; exact hb
    have v1 := e_right D hd ω ⟨a, ha'⟩
    have v2 := e_right D hd ω ⟨b, hb'⟩
    refine ⟨(Fin.natAdd _ ⟨a, ha'⟩, Fin.natAdd _ ⟨b, hb'⟩), ?_, Fin.ext ?_⟩
    · rw [mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, fun e' => hab ?_⟩
      simpa using congrArg Fin.val e'
    · show ((e ω).2 (Fin.natAdd _ ⟨a, ha'⟩)).val = ((e ω).2 (Fin.natAdd _ ⟨b, hb'⟩)).val
      rw [v1, v2]
      exact hlow

end
end Uniform2752.Top.Allowance
