import Uniform2752QuietGroup

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the coupled pairs are replaced one at a time, after the singles of `Uniform2752QuietGroup`.
Statement first. `PairOK`: the data of a coupled pair `m` (`A m q` pairwise disjoint, `0 ≤ Mb m`, `fill` of the second member nonnegative,
`(B m q).card ≤ Mb m` with `Bounds` for every prefix, and the union of the `A m q` with `card ≤ MU m` and `Bounds`; these are `pair_hin`'s
hypotheses). `group_pair_step`: replacing the pair `m ∉ Rp` by `Mb m * MU m * fillU * fillB` does not decrease `groupPhi` for a `FlatFn`
test function (via `quiet_pair_step` and `pair_hin`, with the measure of all the other groups held fixed). `quiet_pairs_le`: induction over the
pairs. `quiet_group_le`: `groupPhi ∅ ∅ ≤ groupPhi Sg Mp`.
The hypotheses are jointly satisfiable (for example `Sg = ∅` and `Mp = ∅`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section

variable {H X K P : Type} [Fintype H] [DecidableEq H] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype P]

def PairOK (p : X → Path) (c : Site) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ)
    (m : K) : Prop :=
  Set.PairwiseDisjoint (↑(univ : Finset P)) (A m) ∧ 0 ≤ Mb m ∧
    (∀ s, 0 ≤ fill c (aB m) (qB m) s) ∧
    (∀ q, ((B m q).card : ℚ) ≤ Mb m) ∧
    (∀ q, Bounds c (distribution p (B m q) (Mb m) c) (aB m) (qB m)) ∧
    (((univ.biUnion (A m)).card : ℚ) ≤ MU m) ∧
    Bounds c (distribution p (univ.biUnion (A m)) (MU m) c) (aU m) (qU m)

theorem PairOK.nn (p : X → Path) (c : Site) (A B : K → P → Finset X) (Mb MU aB qB aU qU : K → ℚ)
    (m : K) (h : PairOK p c A B Mb MU aB qB aU qU m) :
    0 ≤ Mb m ∧ 0 ≤ MU m ∧ (∀ s, 0 ≤ fill c (aU m) (qU m) s) ∧ (∀ s, 0 ≤ fill c (aB m) (qB m) s) :=
  ⟨h.2.1, (Nat.cast_nonneg _).trans h.2.2.2.2.2.1, fun s => fillPositive h.2.2.2.2.2.2 s, h.2.2.1⟩

theorem group_pair_step (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (hFl : FlatFn c F)
    (hM : ∀ j ∈ Sg, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j ∈ Sg, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (hP : ∀ m ∈ Mp, PairOK p c A B Mb MU aB qB aU qU m)
    (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j) (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j)
    (hdd : ∀ m ∈ Mp, h1 m ≠ h2 m)
    (hdp : ∀ m ∈ Mp, ∀ m' ∈ Mp, m ≠ m' →
      h1 m ≠ h1 m' ∧ h1 m ≠ h2 m' ∧ h2 m ≠ h1 m' ∧ h2 m ≠ h2 m')
    (R : Finset H) (Rp : Finset K) (m : K) (hm : m ∈ Mp) (hRp : m ∉ Rp) :
    groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R Rp ≤
      groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R (insert m Rp) := by
  unfold groupPhi
  let ν : (H → Site) → ℚ := fun e =>
    (∏ j ∈ Sg, hybW p S M c a q R j (e j)) *
      ∏ m' ∈ Mp.erase m, pairW p A B Mb MU aB qB aU qU c Rp m' (e (h1 m')) (e (h2 m'))
  have hν0 : ∀ e, 0 ≤ ν e := fun e =>
    mul_nonneg (prod_nonneg fun j hj => hybW_nn p S M a q c j (hM j hj) (hb j hj) R _)
      (prod_nonneg fun m' hm' =>
        pairW_nn p A B Mb MU aB qB aU qU c m' (PairOK.nn p c A B Mb MU aB qB aU qU m'
          (hP m' (mem_of_mem_erase hm'))).1
          (PairOK.nn p c A B Mb MU aB qB aU qU m' (hP m' (mem_of_mem_erase hm'))).2.1
          (PairOK.nn p c A B Mb MU aB qB aU qU m' (hP m' (mem_of_mem_erase hm'))).2.2.1
          (PairOK.nn p c A B Mb MU aB qB aU qU m' (hP m' (mem_of_mem_erase hm'))).2.2.2 Rp _ _)
  have hνu : ∀ e s t, ν (Function.update (Function.update e (h1 m) s) (h2 m) t) = ν e := by
    intro e s t
    show (∏ j ∈ Sg, hybW p S M c a q R j
          ((Function.update (Function.update e (h1 m) s) (h2 m) t) j)) *
        ∏ m' ∈ Mp.erase m, pairW p A B Mb MU aB qB aU qU c Rp m'
          ((Function.update (Function.update e (h1 m) s) (h2 m) t) (h1 m'))
          ((Function.update (Function.update e (h1 m) s) (h2 m) t) (h2 m')) =
      (∏ j ∈ Sg, hybW p S M c a q R j (e j)) *
        ∏ m' ∈ Mp.erase m, pairW p A B Mb MU aB qB aU qU c Rp m' (e (h1 m')) (e (h2 m'))
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (hd2 m hm j hj).symm, Function.update_of_ne (hd1 m hm j hj).symm]
    · refine prod_congr rfl fun m' hm' => ?_
      have hne : m ≠ m' := (ne_of_mem_erase hm').symm
      have hmm := hdp m hm m' (mem_of_mem_erase hm') hne
      rw [Function.update_of_ne hmm.2.2.1.symm, Function.update_of_ne hmm.1.symm,
        Function.update_of_ne hmm.2.2.2.symm, Function.update_of_ne hmm.2.1.symm]
  have hhn : ∀ s1 s2, pairW p A B Mb MU aB qB aU qU c Rp m s1 s2 =
      ∑ q', (countSite p (A m q') s1 : ℚ) * (countSite p (B m q') s2 : ℚ) := by
    intro s1 s2; simp [pairW, hRp]
  have hhy : ∀ s1 s2, pairW p A B Mb MU aB qB aU qU c (insert m Rp) m s1 s2 =
      Mb m * MU m * fill c (aU m) (qU m) s1 * fill c (aB m) (qB m) s2 := by
    intro s1 s2; simp [pairW]
  have hrest : ∀ m' ∈ Mp.erase m, ∀ s1 s2, pairW p A B Mb MU aB qB aU qU c (insert m Rp) m' s1 s2 =
      pairW p A B Mb MU aB qB aU qU c Rp m' s1 s2 := by
    intro m' hm' s1 s2
    have hne : m' ≠ m := ne_of_mem_erase hm'
    simp [pairW, hne]
  have hL : ∀ e : H → Site, (∏ j ∈ Sg, hybW p S M c a q R j (e j)) *
      (∏ m' ∈ Mp, pairW p A B Mb MU aB qB aU qU c Rp m' (e (h1 m')) (e (h2 m'))) * F e =
      ν e * (∑ q', (countSite p (A m q') (e (h1 m)) : ℚ) * (countSite p (B m q') (e (h2 m)) : ℚ)) *
        F e := by
    intro e
    rw [← Finset.mul_prod_erase Mp
      (fun m' => pairW p A B Mb MU aB qB aU qU c Rp m' (e (h1 m')) (e (h2 m'))) hm, hhn]
    simp only [ν]
    ring
  have hRr : ∀ e : H → Site, (∏ j ∈ Sg, hybW p S M c a q R j (e j)) *
      (∏ m' ∈ Mp, pairW p A B Mb MU aB qB aU qU c (insert m Rp) m' (e (h1 m')) (e (h2 m'))) *
        F e =
      ν e * (Mb m * MU m * fill c (aU m) (qU m) (e (h1 m)) * fill c (aB m) (qB m) (e (h2 m))) *
        F e := by
    intro e
    rw [← Finset.mul_prod_erase Mp
      (fun m' => pairW p A B Mb MU aB qB aU qU c (insert m Rp) m' (e (h1 m')) (e (h2 m'))) hm, hhy]
    have hpr : ∏ m' ∈ Mp.erase m,
        pairW p A B Mb MU aB qB aU qU c (insert m Rp) m' (e (h1 m')) (e (h2 m')) =
        ∏ m' ∈ Mp.erase m, pairW p A B Mb MU aB qB aU qU c Rp m' (e (h1 m')) (e (h2 m')) :=
      prod_congr rfl fun m' hm' => hrest m' hm' _ _
    rw [hpr]
    simp only [ν]
    ring
  obtain ⟨hdis, hMb, hfB, hBc, hB, hUc, hU⟩ := hP m hm
  calc _ = ∑ e : H → Site, ν e *
        (∑ q', (countSite p (A m q') (e (h1 m)) : ℚ) * (countSite p (B m q') (e (h2 m)) : ℚ)) * F e :=
        sum_congr rfl fun e _ => hL e
    _ ≤ ∑ e : H → Site, ν e *
        (Mb m * MU m * fill c (aU m) (qU m) (e (h1 m)) * fill c (aB m) (qB m) (e (h2 m))) * F e :=
        quiet_pair_step (h1 m) (h2 m) (hdd m hm) ν hν0 hνu
          (fun s1 s2 => ∑ q', (countSite p (A m q') s1 : ℚ) * (countSite p (B m q') s2 : ℚ))
          (fun s1 s2 => Mb m * MU m * fill c (aU m) (qU m) s1 * fill c (aB m) (qB m) s2) F
          (fun e0 => pair_hin p (A m) (B m) hdis (Mb m) (MU m) hMb c (aB m) (qB m) (aU m) (qU m)
            hfB hBc hB hUc hU (h1 m) (h2 m) (hdd m hm) e0 F hFl.nn
            (fun e s => hFl.flat e (h1 m) s) (fun e => hFl.mono e (h1 m)) (fun e => hFl.cen e (h1 m))
            (fun e s => hFl.flat e (h2 m) s) (fun e => hFl.mono e (h2 m)) (fun e => hFl.cen e (h2 m)))
    _ = _ := (sum_congr rfl fun e _ => hRr e).symm

theorem quiet_pairs_le (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (hFl : FlatFn c F)
    (hM : ∀ j ∈ Sg, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j ∈ Sg, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (hP : ∀ m ∈ Mp, PairOK p c A B Mb MU aB qB aU qU m)
    (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j) (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j)
    (hdd : ∀ m ∈ Mp, h1 m ≠ h2 m)
    (hdp : ∀ m ∈ Mp, ∀ m' ∈ Mp, m ≠ m' →
      h1 m ≠ h1 m' ∧ h1 m ≠ h2 m' ∧ h2 m ≠ h1 m' ∧ h2 m ≠ h2 m')
    (R : Finset H) :
    ∀ Rp : Finset K, Rp ⊆ Mp →
      groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R ∅ ≤
        groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F R Rp := by
  intro Rp
  induction Rp using Finset.induction_on with
  | empty => intro _; exact le_rfl
  | insert m Rp hRp ih =>
    intro hsub
    exact (ih ((subset_insert m Rp).trans hsub)).trans
      (group_pair_step p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F hFl hM hb hP hd2 hd1 hdd hdp
        R Rp m (hsub (mem_insert_self m Rp)) hRp)

theorem quiet_group_le (p : X → Path) (c : Site) (Sg : Finset H) (S : H → Finset X)
    (M a q : H → ℚ) (Mp : Finset K) (h1 h2 : K → H) (A B : K → P → Finset X)
    (Mb MU aB qB aU qU : K → ℚ) (F : (H → Site) → ℚ) (hFl : FlatFn c F)
    (hM : ∀ j ∈ Sg, ((S j).card : ℚ) ≤ M j)
    (hb : ∀ j ∈ Sg, Bounds c (distribution p (S j) (M j) c) (a j) (q j))
    (hP : ∀ m ∈ Mp, PairOK p c A B Mb MU aB qB aU qU m)
    (hd2 : ∀ m ∈ Mp, ∀ j ∈ Sg, h2 m ≠ j) (hd1 : ∀ m ∈ Mp, ∀ j ∈ Sg, h1 m ≠ j)
    (hdd : ∀ m ∈ Mp, h1 m ≠ h2 m)
    (hdp : ∀ m ∈ Mp, ∀ m' ∈ Mp, m ≠ m' →
      h1 m ≠ h1 m' ∧ h1 m ≠ h2 m' ∧ h2 m ≠ h1 m' ∧ h2 m ≠ h2 m') :
    groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F ∅ ∅ ≤
      groupPhi p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F Sg Mp := by
  have hpair : ∀ m ∈ Mp, 0 ≤ Mb m ∧ 0 ≤ MU m ∧ (∀ s, 0 ≤ fill c (aU m) (qU m) s) ∧
      (∀ s, 0 ≤ fill c (aB m) (qB m) s) :=
    fun m hm => PairOK.nn p c A B Mb MU aB qB aU qU m (hP m hm)
  exact (singles_le p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F hFl hM hb hpair hd1 hd2 ∅
    Sg (subset_refl Sg)).trans
    (quiet_pairs_le p c Sg S M a q Mp h1 h2 A B Mb MU aB qB aU qU F hFl hM hb hP hd2 hd1 hdd hdp Sg Mp
      (subset_refl Mp))

#print axioms group_pair_step
#print axioms quiet_pairs_le
#print axioms quiet_group_le
end
end Short2755.Primary.RootGame.Alias29.Reentry
