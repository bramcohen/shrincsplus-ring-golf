import Uniform2754HighSourceOrderedEventOrdRunsOfSep
/-!
The run lengths are invariant under a rotation of the cycle, as a multiset (amine).
DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Piece 4 of 4 for `runsOf` (stacked on `OrdRunsOfSep`).

Translating `P` by `d` (`P.image (· + d)`) translates the starts and keeps every run length, so the MULTISET of the run lengths is
unchanged: `runsOfZ_image_add`.  With `cc (sh x) = cc x + 1`, the same holds for the site rotation `S ↦ S.image sh`:
`runsOfZ_image_sh`.  (The list order is fixed by the starting convention of `OrdRunsOfDef`, increasing `ZMod.val` of the first chain
value, so the lists of `P` and of its translate differ by a cyclic shift of the cycle of runs; the statement here is the
multiset part, which is what the gas needs.)

* `mem_image_add`, `startsOf_image_add`, `runLenAux_image_add`, `runLen_image_add` : starts and lengths move with `P`.
* `runsOfZ_coe` : the multiset of `runsOfZ P` is `(startsOf P).val.map (runLen P)`.
* `runsOfZ_image_add`, `image_cc_sh`, `runsOfZ_image_sh`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem mem_image_add {P : Finset (ZMod 2049)} {d x : ZMod 2049} :
    x ∈ P.image (fun y => y + d) ↔ x - d ∈ P := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨x - d, h, sub_add_cancel x d⟩

theorem startsOf_image_add (P : Finset (ZMod 2049)) (d : ZMod 2049) :
    startsOf (P.image (fun y => y + d)) = (startsOf P).image (fun y => y + d) := by
  ext c
  rw [mem_startsOf, mem_image_add, mem_image_add, Finset.mem_image]
  have e : c - 1 - d = c - d - 1 := by ring
  rw [e]
  constructor
  · intro h
    exact ⟨c - d, mem_startsOf.2 h, sub_add_cancel c d⟩
  · rintro ⟨a, ha, rfl⟩
    have := mem_startsOf.1 ha
    simpa using this

theorem runLenAux_image_add (P : Finset (ZMod 2049)) (d : ZMod 2049) : ∀ (n : ℕ) (c : ZMod 2049),
    runLenAux (P.image (fun y => y + d)) (c + d) n = runLenAux P c n := by
  intro n
  induction n with
  | zero => intro c; simp [runLenAux]
  | succ n ih =>
    intro c
    have h : c + d ∈ P.image (fun y => y + d) ↔ c ∈ P := by
      rw [mem_image_add, add_sub_cancel_right]
    have e : c + d + 1 = c + 1 + d := by ring
    simp only [runLenAux]
    by_cases hc : c ∈ P
    · rw [if_pos (h.2 hc), if_pos hc, e, ih (c + 1)]
    · rw [if_neg (fun h' => hc (h.1 h')), if_neg hc]

theorem runLen_image_add (P : Finset (ZMod 2049)) (d c : ZMod 2049) :
    runLen (P.image (fun y => y + d)) (c + d) = runLen P c :=
  runLenAux_image_add P d 2049 c

theorem runsOfZ_coe (P : Finset (ZMod 2049)) :
    (runsOfZ P : Multiset ℕ) = (startsOf P).val.map (runLen P) := by
  rw [runsOfZ_eq]
  have hnd := startVals_nodup P
  have hmem : ∀ v : ℕ, v ∈ startVals P ↔ v < 2049 ∧ (v : ZMod 2049) ∈ startsOf P :=
    fun v => mem_startVals
  generalize startVals P = L at hnd hmem ⊢
  have h : (L : Multiset ℕ).map (fun v : ℕ => (v : ZMod 2049)) = (startsOf P).val := by
    refine (Multiset.Nodup.ext ?_ (startsOf P).nodup).2 ?_
    · refine Multiset.Nodup.map_on ?_ (Multiset.coe_nodup.2 hnd)
      intro v hv w hw hvw
      have h1 := ((hmem v).1 (Multiset.mem_coe.1 hv)).1
      have h2 := ((hmem w).1 (Multiset.mem_coe.1 hw)).1
      have := (ZMod.natCast_eq_natCast_iff' v w 2049).1 hvw
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    · intro a
      rw [Multiset.mem_map, Finset.mem_val]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ((hmem v).1 (Multiset.mem_coe.1 hv)).2
      · intro ha
        refine ⟨a.val, ?_, ZMod.natCast_zmod_val a⟩
        rw [Multiset.mem_coe, hmem]
        exact ⟨ZMod.val_lt a, by rw [ZMod.natCast_zmod_val]; exact ha⟩
  rw [← Multiset.map_coe, ← h, Multiset.map_map]
  rfl

theorem runsOfZ_image_add (P : Finset (ZMod 2049)) (d : ZMod 2049) :
    (runsOfZ (P.image (fun y => y + d)) : Multiset ℕ) = (runsOfZ P : Multiset ℕ) := by
  rw [runsOfZ_coe, runsOfZ_coe, startsOf_image_add,
    Finset.image_val_of_injOn (fun a _ b _ hab => add_right_cancel hab), Multiset.map_map]
  exact Multiset.map_congr rfl (fun c _ => runLen_image_add P d c)

theorem image_cc_sh (S : Finset Site) :
    (S.image sh).image cc = (S.image cc).image (fun y => y + 1) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun x _ => cc_sh x)

theorem runsOfZ_image_sh (S : Finset Site) :
    (runsOfZ ((S.image sh).image cc) : Multiset ℕ) = (runsOfZ (S.image cc) : Multiset ℕ) := by
  rw [image_cc_sh]
  exact runsOfZ_image_add (S.image cc) 1

#print axioms mem_image_add
#print axioms startsOf_image_add
#print axioms runLenAux_image_add
#print axioms runLen_image_add
#print axioms runsOfZ_coe
#print axioms runsOfZ_image_add
#print axioms image_cc_sh
#print axioms runsOfZ_image_sh
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
