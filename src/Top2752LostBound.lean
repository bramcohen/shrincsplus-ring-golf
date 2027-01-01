import Top2752RecoveryDedup
import Top2752KeygenTie
import Top2752ScanPrefix
import Top2752Open
import Uniform2752KeyFailure

/-!
# Empty-root coupling and `Plan.lost_bound` for the two-pass 2,752 HT3 keygen scan

Statement.

* `fullPass_picked` and `open3_fullPass_ok`: value bounds and valid HT3 leaf openings for any pair
  returned by `fullPass T` (covering both first-pass selection and second-pass recovery).
* `D_lost d sk`, `covers_lost`, `draws_lost d sk`, and `onMiss_lost`: for any `d : Keygen.Plan A`
  whose tree is `Option.map f <$> Top.root scanFull sk` (in particular `KeygenTie.plan`), constructs
  the 411 site `Draw`s over `(D_lost d sk → BitVec 256)` and discharges `EmptyRoot` on every top
  search miss via `recover_confluence`, `bDedup_pass`, `bDedup_root_miss`, `bDedup_prefix_indep`,
  and `Uniform2752.Top.Pass.emptyRoot`.
* `plan_lost_bound` and `keygenTie_lost_bound`:
  `Pr[fun l => l = true | withRandomOracle (KeygenTie.plan.lost sk)] ≤ 717 / 2 ^ 142`.
* `keygenTie_evidence_direct` and `keygenTie_evidence_split`: specializations of
  `Uniform2752KeyFailure.evidence_direct` and `evidence_split` with `D_lost`, `covers_lost`,
  `draws_lost`, and `onMiss_lost` discharged.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf merkleNodeOf_toNat InMerkle)
set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### Value bounds and HT3 leaf openings for `fullPass` -/

theorem fullPass_picked (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) :
    a.val.toNat < 131 * 2 ^ 120 ∧ b.val.toNat < 131 * 2 ^ 120 ∧
      a.val.toNat % 2 ^ 120 % 2 ^ 19 = b.val.toNat % 2 ^ 120 % 2 ^ 19 := by
  obtain ⟨va, vb, ag⟩ := fullPass_valid h T e
  have sa := (route_small h T _ a [] va).1
  have sb := (route_small h T _ b [] vb).1
  have m : modulus 1 = 2 ^ 19 := rfl
  unfold agree at ag
  rw [m] at ag
  exact ⟨sa, sb, beq_iff_eq.mp ag⟩

theorem open3_fullPass_ok (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) (lf : Nat) (hlf : lf < 412) :
    ∃ n v, (open3 (a, b) lf).leaf = some (heapOf lf, n, v) ∧
      n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
      rebuild h v (open3 (a, b) lf).steps = (open3 (a, b) lf).top ∧
      (open3 (a, b) lf).top.toNat % 2 ^ 120 % 2 ^ 19 =
        (open3 (a, b) lf).topSib.toNat % 2 ^ 120 % 2 ^ 19 ∧
      (open3 (a, b) lf).steps.map ClimbStep.j = ancestors (heapOf lf) ∧
      (∀ s ∈ (open3 (a, b) lf).steps,
        s.cur.toNat % 2 ^ 120 % modulus s.j = s.sib.toNat % 2 ^ 120 % modulus s.j ∧
        InMerkle s.cur ∧ InMerkle s.sib) ∧
      InMerkle (open3 (a, b) lf).top ∧ InMerkle (open3 (a, b) lf).topSib := by
  obtain ⟨va, vb, ag⟩ := fullPass_valid h T e
  obtain ⟨hr, hleaf, _⟩ := heap_routes ⟨lf, hlf⟩
  have m : modulus 1 = 2 ^ 19 := rfl
  have agr : a.val.toNat % 2 ^ 120 % 2 ^ 19 = b.val.toNat % 2 ^ 120 % 2 ^ 19 := by
    unfold agree at ag; rw [m] at ag; exact beq_iff_eq.mp ag
  have key : ∀ (S : Shape) (c : Tree), Tree.Valid h T S c →
      S.route (rest lf) = some (ancestors (heapOf lf), heapOf lf) →
      ∃ n v, (c.route (rest lf)).2 = some (heapOf lf, n, v) ∧
        n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
        rebuild h v (c.route (rest lf)).1 = c.val ∧
        (c.route (rest lf)).1.map ClimbStep.j = ancestors (heapOf lf) ∧
        ∀ s ∈ (c.route (rest lf)).1,
          s.cur.toNat % 2 ^ 120 % modulus s.j = s.sib.toNat % 2 ^ 120 % modulus s.j ∧
          InMerkle s.cur ∧ InMerkle s.sib := by
    intro S c vc hS
    obtain ⟨n, v, hc⟩ := route_reach h T S c (rest lf) vc hS
    obtain ⟨rb, ra, rs, hn, hv⟩ := route_facts h T S c (rest lf) vc hc
    rw [hS] at rs
    have js : ancestors (heapOf lf) = (c.route (rest lf)).1.map ClimbStep.j :=
      (Prod.mk.inj (Option.some.inj rs)).1
    have sm := route_small h T S c (rest lf) vc
    refine ⟨n, v, hc, hn, ?_, rb, js.symm, fun s hs => ⟨ra s hs, sm.2 s hs⟩⟩
    rw [hv, hleaf]
  have sa := route_small h T _ a [] va
  have sb := route_small h T _ b [] vb
  unfold open3
  cases hs : side lf with
  | false =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ a va hr
    exact ⟨n, v, k0, k1, k2, k3, agr, k4, k5, sa.1, sb.1⟩
  | true =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ b vb hr
    exact ⟨n, v, k0, k1, k2, k3, agr.symm, k4, k5, sb.1, sa.1⟩

end Alias29.U2752.Top

namespace Alias29.U2752.LostBound
open ShrincsGolf OracleComp OracleComp.EvalDist Alias29.Contest
open Uniform2752.Top
open Alias29.U2752.Top
open Alias29.Images.FieldTree (Node merkleNodeOf merkleNodeOf_toNat)
set_option autoImplicit false
set_option maxRecDepth 64000
noncomputable section
attribute [local irreducible] footprint

/-! ### Helper lemmas: `merkleNodeOf` low bits, `QAll` congruence, and embedding extension -/

theorem merkleNodeOf_low (v : BitVec 256) :
    (merkleNodeOf v).toNat % 2 ^ 120 = v.toNat % 2 ^ 120 := by
  rw [merkleNodeOf_toNat, Nat.add_mul_mod_self_right]
  simp [BitVec.extractLsb'_toNat]

theorem eval_eq_of_qall (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α)
    (hp : Uniform2752.KeyTreeSep.QAll P p) {h₁ h₂ : Hash} (hag : ∀ q, P q → h₁ q = h₂ q) :
    evalWithAnswerFn h₁ p = evalWithAnswerFn h₂ p := by
  unfold Uniform2752.KeyTreeSep.QAll at hp
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind u k ih =>
    rw [OracleComp.construct_query_bind] at hp
    simp only [evalWithAnswerFn_bind]
    have hu : evalWithAnswerFn h₁ (HashSpec.query u : OracleComp HashSpec (BitVec 256)) =
        evalWithAnswerFn h₂ (HashSpec.query u : OracleComp HashSpec (BitVec 256)) :=
      hag u hp.1
    rw [hu]
    exact ih _ (hp.2 _)

def fullFinList (m : Nat) (L : List (Fin m)) : List (Fin m) :=
  L ++ (List.finRange m).filter (fun x => !decide (x ∈ L))

theorem fullFinList_nodup (m : Nat) {L : List (Fin m)} (hnd : L.Nodup) :
    (fullFinList m L).Nodup := by
  unfold fullFinList
  rw [List.nodup_append]
  refine ⟨hnd, (List.nodup_finRange m).filter _, ?_⟩
  intro a ha b hb eq
  subst eq
  have hf := (List.mem_filter.mp hb).2
  simp [ha] at hf

theorem mem_fullFinList (m : Nat) (L : List (Fin m)) (x : Fin m) :
    x ∈ fullFinList m L := by
  unfold fullFinList
  rw [List.mem_append]
  by_cases hx : x ∈ L
  · exact Or.inl hx
  · refine Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩)
    simp [hx]

theorem length_fullFinList_ge (m : Nat) (L : List (Fin m)) :
    m ≤ (fullFinList m L).length := by
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ (fullFinList m L).toFinset.card :=
      Finset.card_le_card fun x _ => List.mem_toFinset.mpr (mem_fullFinList m L x)
    _ ≤ (fullFinList m L).length := List.toFinset_card_le _

def extendNodupToEmbedding {k m : Nat} (hkm : k ≤ m) (L : List (Fin m)) (hnd : L.Nodup) :
    Fin k ↪ Fin m where
  toFun j := (fullFinList m L)[j.val]'(lt_of_lt_of_le j.isLt (hkm.trans (length_fullFinList_ge m L)))
  inj' j1 j2 heq := by
    have hnd_full := fullFinList_nodup m hnd
    have l1 := lt_of_lt_of_le j1.isLt (hkm.trans (length_fullFinList_ge m L))
    have l2 := lt_of_lt_of_le j2.isLt (hkm.trans (length_fullFinList_ge m L))
    have eq := nodup_get_inj hnd_full (i := ⟨j1.val, l1⟩) (j := ⟨j2.val, l2⟩) heq
    exact Fin.ext (by simpa using congrArg Fin.val eq)

theorem extendNodupToEmbedding_prefix {k m : Nat} (hkm : k ≤ m) (L : List (Fin m))
    (hnd : L.Nodup) (j : Fin k) (hj : j.val < L.length) :
    extendNodupToEmbedding hkm L hnd j = L[j.val]'hj := by
  simp only [extendNodupToEmbedding, Function.Embedding.coeFn_mk, fullFinList]
  exact List.getElem_append_left hj

def mapSub {α β : Type} {P : α → Prop} :
    (l : List α) → (∀ x ∈ l, P x) → (Subtype P → β) → List β
  | [], _, _ => []
  | x :: xs, hx, f =>
    f ⟨x, hx x (List.mem_cons_self ..)⟩ ::
      mapSub xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) f

theorem mapSub_length {α β : Type} {P : α → Prop} :
    ∀ (l : List α) (hl : ∀ x ∈ l, P x) (f : Subtype P → β),
      (mapSub l hl f).length = l.length
  | [], _, _ => rfl
  | _ :: xs, _, f => congrArg Nat.succ (mapSub_length xs _ f)

theorem mapSub_getElem {α β : Type} {P : α → Prop} :
    ∀ (l : List α) (hl : ∀ x ∈ l, P x) (f : Subtype P → β)
      (k : Nat) (hk : k < (mapSub l hl f).length),
      (mapSub l hl f)[k]'hk =
        f ⟨l[k]'(by rwa [← mapSub_length l hl f]),
          hl _ (List.getElem_mem (by rwa [← mapSub_length l hl f]))⟩
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: xs, hl, f, k + 1, hk =>
    mapSub_getElem xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) f k
      (Nat.lt_of_succ_lt_succ hk)

theorem mem_mapSub {α β : Type} {P : α → Prop} :
    ∀ (l : List α) (hl : ∀ x ∈ l, P x) (f : Subtype P → β) (y : β),
      y ∈ mapSub l hl f → ∃ x : Subtype P, x.val ∈ l ∧ f x = y
  | [], _, _, _, hy => absurd hy List.not_mem_nil
  | x :: xs, hl, f, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact ⟨⟨x, hl x (List.mem_cons_self ..)⟩, List.mem_cons_self .., rfl⟩
    · obtain ⟨z, hz_mem, hfz⟩ := mem_mapSub xs _ f y hrest
      exact ⟨z, List.mem_cons_of_mem _ hz_mem, hfz⟩

theorem mapSub_nodup {α β : Type} {P : α → Prop} :
    ∀ (l : List α) (hl : ∀ x ∈ l, P x) (f : Subtype P → β),
      l.Nodup → (∀ u v, f u = f v → u.val = v.val) → (mapSub l hl f).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | x :: xs, hl, f, hnd, hinj => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, mapSub_nodup xs _ f hnd_xs hinj⟩
    intro hmem
    obtain ⟨z, hz_mem, hfz⟩ := mem_mapSub xs _ f _ hmem
    have eq_val : z.val = x := hinj z ⟨x, hl x (List.mem_cons_self ..)⟩ hfz
    exact hx_not (eq_val ▸ hz_mem)

/-! ### Table domain `D_lost`, child-pair partition, and site `Draw`s -/

def D_lost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) : Finset Query :=
  footprint (liftM (d.lost sk) : OracleComp World Bool) ∪ Tape.Dscan

theorem covers_lost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) :
    footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D_lost d sk :=
  Finset.subset_union_left

theorem Dscan_sub_D_lost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) :
    Tape.Dscan ⊆ D_lost d sk :=
  Finset.subset_union_right

def isChildPair (i : Site) (q : Query) : Bool :=
  (scanNode q == some (2 * (i.val + 1))) || (scanNode q == some (2 * (i.val + 1) + 1))

def D_pair {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) : Finset Query :=
  (D_lost d sk).filter fun q => isChildPair i q = true

def D_other {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) : Finset Query :=
  (D_lost d sk).filter fun q => isChildPair i q = false

abbrev PrefixLost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) : Type :=
  (D_other d sk i → BitVec 256) × (D_pair d sk i → Fin (2 ^ 136))

def ePair {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) :
    D_pair d sk i ≃ Fin (Fintype.card (D_pair d sk i)) :=
  Fintype.equivFin (D_pair d sk i)

def split_lost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) :
    (D_lost d sk → BitVec 256) ≃
      PrefixLost d sk i × (Fin (Fintype.card (D_pair d sk i)) → Fin (2 ^ 120)) where
  toFun g :=
    ((fun qo => g ⟨qo.val, (Finset.mem_filter.mp qo.2).1⟩,
      fun qp => (Allowance.lowHigh (g ⟨qp.val, (Finset.mem_filter.mp qp.2).1⟩)).2),
     fun a =>
       let qp := (ePair d sk i).symm a
       (Allowance.lowHigh (g ⟨qp.val, (Finset.mem_filter.mp qp.2).1⟩)).1)
  invFun x q :=
    if hp : isChildPair i q.val = true then
      let qp : D_pair d sk i := ⟨q.val, Finset.mem_filter.mpr ⟨q.2, hp⟩⟩
      Allowance.lowHigh.symm (x.2 (ePair d sk i qp), x.1.2 qp)
    else
      let qo : D_other d sk i := ⟨q.val, Finset.mem_filter.mpr ⟨q.2, Bool.eq_false_iff.mpr hp⟩⟩
      x.1.1 qo
  left_inv g := by
    funext ⟨q, hq⟩
    dsimp only
    split_ifs with hp
    · simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply]
    · rfl
  right_inv := by
    rintro ⟨⟨p1, p2⟩, lows⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext ⟨q, hqo⟩
      obtain ⟨hq, hfalse⟩ := Finset.mem_filter.mp hqo
      have hnot : ¬ isChildPair i q = true := by rw [hfalse]; decide
      dsimp only
      rw [dif_neg hnot]
    · funext ⟨q, hqp⟩
      obtain ⟨hq, htrue⟩ := Finset.mem_filter.mp hqp
      dsimp only
      rw [dif_pos htrue, Equiv.apply_symm_apply]
    · funext a
      dsimp only
      set qp := (ePair d sk i).symm a
      obtain ⟨hq, htrue⟩ := Finset.mem_filter.mp qp.2
      rw [dif_pos htrue]
      have he : ePair d sk i ⟨qp.val, Finset.mem_filter.mpr ⟨hq, htrue⟩⟩ = a := by
        show ePair d sk i qp = a
        exact Equiv.apply_symm_apply _ a
      rw [he, Equiv.apply_symm_apply]

theorem split_lost_symm_off_pair {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (x : PrefixLost d sk i × (Fin (Fintype.card (D_pair d sk i)) → Fin (2 ^ 120)))
    (q : D_lost d sk) (hnot : ¬ isChildPair i q.val = true) :
    (split_lost d sk i).symm x q =
      x.1.1 ⟨q.val, Finset.mem_filter.mpr ⟨q.2, Bool.eq_false_iff.mpr hnot⟩⟩ := by
  change (if hp : isChildPair i q.val = true then _ else _) = _
  exact dif_neg hnot

theorem split_lost_snd_ePair_val {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (g : D_lost d sk → BitVec 256) (qp : D_pair d sk i) :
    ((split_lost d sk i g).2 (ePair d sk i qp)).val =
      (g ⟨qp.val, (Finset.mem_filter.mp qp.2).1⟩).toNat % 2 ^ 120 := by
  have h1 : (split_lost d sk i g).2 (ePair d sk i qp) =
      (Allowance.lowHigh (g ⟨qp.val, (Finset.mem_filter.mp qp.2).1⟩)).1 := by
    change (Allowance.lowHigh (g ⟨((ePair d sk i).symm (ePair d sk i qp)).val, _⟩)).1 = _
    simp only [Equiv.symm_apply_apply]
  rw [h1]
  rfl

theorem card_D_pair_ge {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) :
    4 * (spec i).child ≤ Fintype.card (D_pair d sk i) := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  have hsched : 4 * (spec i).child ≤ 2 ^ 15 := (schedule i).2.1
  let f (x : Fin (2 ^ 15)) : Query :=
    if 412 ≤ 2 * (i.val + 1) then tipQuery (2 * (i.val + 1)) 0 (BitVec.ofNat 129 x.val, 0, 0)
    else joinQuery (2 * (i.val + 1)) (BitVec.ofNat 129 x.val) 0
  have hf_mem : ∀ x : Fin (2 ^ 15), f x ∈ D_pair d sk i := by
    intro x
    refine Finset.mem_filter.mpr ⟨Dscan_sub_D_lost d sk ?_, ?_⟩
    · rw [Tape.Dscan, Set.Finite.mem_toFinset, Tape.slotSet, Set.mem_union,
        Set.mem_range, Set.mem_range]
      dsimp only [f]
      by_cases htip : 412 ≤ 2 * (i.val + 1)
      · rw [if_pos htip]
        exact Or.inl ⟨(⟨2 * (i.val + 1), by omega⟩, ⟨0, by decide⟩,
          (BitVec.ofNat 129 x.val, 0, 0)), rfl⟩
      · rw [if_neg htip]
        exact Or.inr ⟨(⟨2 * (i.val + 1), by omega⟩, BitVec.ofNat 129 x.val, 0), rfl⟩
    · unfold isChildPair
      dsimp only [f]
      by_cases htip : 412 ≤ 2 * (i.val + 1)
      · rw [if_pos htip, scanNode_tipQuery htip (by omega)]
        simp
      · rw [if_neg htip, scanNode_joinQuery (by omega) (by omega)]
        simp
  let emb (x : Fin (2 ^ 15)) : D_pair d sk i := ⟨f x, hf_mem x⟩
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hfeq : f x = f y := congrArg Subtype.val hxy
    dsimp only [f] at hfeq
    have bv_inj : BitVec.ofNat 129 x.val = BitVec.ofNat 129 y.val → x = y := by
      intro hbv
      have hn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at hn
      have hx_lt : x.val < 2 ^ 129 := lt_trans x.isLt (by decide)
      have hy_lt : y.val < 2 ^ 129 := lt_trans y.isLt (by decide)
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hn
      exact Fin.ext hn
    by_cases htip : 412 ≤ 2 * (i.val + 1)
    · rw [if_pos htip, if_pos htip] at hfeq
      have ht := (tipQuery_inj htip (by omega) htip (by omega)
        (by decide : 0 < 128) (by decide : 0 < 128) hfeq).2.2
      exact bv_inj (congrArg Prod.fst ht)
    · rw [if_neg htip, if_neg htip] at hfeq
      exact bv_inj (joinQuery_inj (by omega) (by omega) (by omega) (by omega) hfeq).2.1
  have h15 : 2 ^ 15 ≤ Fintype.card (D_pair d sk i) := by
    have := Fintype.card_le_of_injective emb hemb_inj
    simpa using this
  exact hsched.trans h15

def g_pref {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : D_lost d sk → BitVec 256 :=
  (split_lost d sk i).symm (p, fun _ => ⟨0, by positivity⟩)

def h_pref {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : Hash :=
  extend (D_lost d sk) ∅ (g_pref d sk i p)

theorem h_pref_agree_off_pair {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (g : D_lost d sk → BitVec 256) {q : Query} (hoff : isChildPair i q = false) :
    h_pref d sk i ((split_lost d sk i g).1) q = extend (D_lost d sk) ∅ g q := by
  unfold h_pref
  rw [Alias29.Swap.extend_tab, Alias29.Swap.extend_tab]
  unfold Alias29.Swap.tab
  by_cases hq : q ∈ D_lost d sk
  · rw [dif_pos hq, dif_pos hq]
    have hnot : ¬ isChildPair i q = true := by rw [hoff]; decide
    unfold g_pref
    rw [split_lost_symm_off_pair d sk i _ ⟨q, hq⟩ hnot]
    rfl
  · rw [dif_neg hq, dif_neg hq]

theorem bnd_le_two_capAt (c : Nat) : bnd c ≤ 2 * capAt c := by
  unfold bnd
  by_cases htip : 412 ≤ c
  · rw [if_pos htip, capAt_tip htip]; decide
  · rw [if_neg htip]

theorem child_bnds_le (i : Site) :
    bnd (2 * (i.val + 1)) + bnd (2 * (i.val + 1) + 1) ≤ 4 * (spec i).child := by
  have c1 : capAt (2 * (i.val + 1)) = (spec i).child := (schedule i).2.2.1
  have c2 : capAt (2 * (i.val + 1) + 1) = (spec i).child := (schedule i).2.2.2
  have b1 := bnd_le_two_capAt (2 * (i.val + 1))
  have b2 := bnd_le_two_capAt (2 * (i.val + 1) + 1)
  omega

def T_of (h : Hash) (sk : SecretKey) : List (Node × Node × Node) :=
  triples (evalWithAnswerFn h (Alias29.U2752.Top.leaves sk))

theorem T_of_congr (sk : SecretKey) {h₁ h₂ : Hash}
    (hag : ∀ q, scanNode q = none → h₁ q = h₂ q) :
    T_of h₁ sk = T_of h₂ sk :=
  congrArg triples
    (eval_eq_of_qall (fun q => scanNode q = none) (Alias29.U2752.Top.leaves sk)
      (qall_leaves_scanNode sk) hag)

theorem root_scanFull_eq_none_iff (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (Alias29.U2752.Top.root scanFull sk) = none ↔
      evalWithAnswerFn h (fullPass (T_of h sk)) = none := by
  unfold Alias29.U2752.Top.root scanFull T_of
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, Option.map_eq_none_iff]

attribute [irreducible] T_of

def prefQueriesL {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : List Query :=
  dedupQueries (T_of (h_pref d sk i p) sk)
    (cleanHeap (h_pref d sk i p) (T_of (h_pref d sk i p) sk)) (2 * (i.val + 1))

def prefQueriesR {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : List Query :=
  dedupQueries (T_of (h_pref d sk i p) sk)
    (cleanHeap (h_pref d sk i p) (T_of (h_pref d sk i p) sk)) (2 * (i.val + 1) + 1)

theorem prefQueries_mem_D_pair {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (∀ q ∈ prefQueriesL d sk i p, q ∈ D_pair d sk i) ∧
      (∀ q ∈ prefQueriesR d sk i p, q ∈ D_pair d sk i) := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  constructor
  · intro q hq
    have hqn : q ∈ nodeQueries (T_of (h_pref d sk i p) sk)
        (cleanHeap (h_pref d sk i p) (T_of (h_pref d sk i p) sk)) (2 * (i.val + 1)) :=
      (mem_dedupQ _ _).mp hq
    have hd : q ∈ Tape.Dscan :=
      cleanHeap_query_mem_Dscan (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) hqn
    have hs : scanNode q = some (2 * (i.val + 1)) :=
      cleanHeap_query_scanNode (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) hqn
    refine Finset.mem_filter.mpr ⟨Dscan_sub_D_lost d sk hd, ?_⟩
    simp [isChildPair, hs]
  · intro q hq
    have hqn : q ∈ nodeQueries (T_of (h_pref d sk i p) sk)
        (cleanHeap (h_pref d sk i p) (T_of (h_pref d sk i p) sk)) (2 * (i.val + 1) + 1) :=
      (mem_dedupQ _ _).mp hq
    have hd : q ∈ Tape.Dscan :=
      cleanHeap_query_mem_Dscan (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) hqn
    have hs : scanNode q = some (2 * (i.val + 1) + 1) :=
      cleanHeap_query_scanNode (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) hqn
    refine Finset.mem_filter.mpr ⟨Dscan_sub_D_lost d sk hd, ?_⟩
    simp [isChildPair, hs]

def prefPairIndices {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : List (Fin (Fintype.card (D_pair d sk i))) :=
  mapSub (prefQueriesL d sk i p) (prefQueries_mem_D_pair d sk i p).1 (ePair d sk i) ++
    mapSub (prefQueriesR d sk i p) (prefQueries_mem_D_pair d sk i p).2 (ePair d sk i)

theorem prefPairIndices_nodup {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) : (prefPairIndices d sk i p).Nodup := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  have ndL : (prefQueriesL d sk i p).Nodup := dedupQ_nodup _
  have ndR : (prefQueriesR d sk i p).Nodup := dedupQ_nodup _
  unfold prefPairIndices
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact mapSub_nodup _ _ _ ndL fun u v eq => congrArg Subtype.val ((ePair d sk i).injective eq)
  · exact mapSub_nodup _ _ _ ndR fun u v eq => congrArg Subtype.val ((ePair d sk i).injective eq)
  · intro a ha b hb eq
    obtain ⟨⟨q1, _⟩, hq1, rfl⟩ := mem_mapSub _ _ _ a ha
    obtain ⟨⟨q2, _⟩, hq2, hbe⟩ := mem_mapSub _ _ _ b hb
    have hq_eq : q1 = q2 :=
      congrArg Subtype.val ((ePair d sk i).injective (eq.trans hbe.symm))
    subst hq_eq
    have s1 : scanNode q1 = some (2 * (i.val + 1)) :=
      cleanHeap_query_scanNode (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) ((mem_dedupQ _ _).mp hq1)
    have s2 : scanNode q1 = some (2 * (i.val + 1) + 1) :=
      cleanHeap_query_scanNode (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
        (by omega) (by omega) ((mem_dedupQ _ _).mp hq2)
    rw [s1] at s2
    have : 2 * (i.val + 1) = 2 * (i.val + 1) + 1 := Option.some.inj s2
    omega

theorem prefPairIndices_getElem_left {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) (k : Nat) (hk : k < (prefQueriesL d sk i p).length)
    (hlen : k < (prefPairIndices d sk i p).length) :
    (prefPairIndices d sk i p)[k]'hlen =
      ePair d sk i ⟨(prefQueriesL d sk i p)[k]'hk,
        (prefQueries_mem_D_pair d sk i p).1 _ (List.getElem_mem hk)⟩ := by
  revert hlen
  unfold prefPairIndices
  intro hlen
  have hlt : k < (mapSub (prefQueriesL d sk i p)
      (prefQueries_mem_D_pair d sk i p).1 (ePair d sk i)).length := by
    rwa [mapSub_length]
  rw [List.getElem_append_left hlt, mapSub_getElem]

theorem prefPairIndices_getElem_right {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) (k : Nat)
    (hge : (prefQueriesL d sk i p).length ≤ k)
    (hk : k - (prefQueriesL d sk i p).length < (prefQueriesR d sk i p).length)
    (hlen : k < (prefPairIndices d sk i p).length) :
    (prefPairIndices d sk i p)[k]'hlen =
      ePair d sk i ⟨(prefQueriesR d sk i p)[k - (prefQueriesL d sk i p).length]'hk,
        (prefQueries_mem_D_pair d sk i p).2 _ (List.getElem_mem hk)⟩ := by
  revert hlen
  unfold prefPairIndices
  intro hlen
  have hge' : (mapSub (prefQueriesL d sk i p)
      (prefQueries_mem_D_pair d sk i p).1 (ePair d sk i)).length ≤ k := by
    rwa [mapSub_length]
  rw [List.getElem_append_right hge', mapSub_getElem]
  congr 1
  apply Subtype.ext
  simp only [mapSub_length]

theorem prefQueriesL_length {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (prefQueriesL d sk i p).length =
      (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk) (2 * (i.val + 1))).nodes.length := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  exact (bDedup_nodes_length (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
    (by omega) (by omega)).symm

theorem prefQueriesR_length {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (prefQueriesR d sk i p).length =
      (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk) (2 * (i.val + 1) + 1)).nodes.length := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  exact (bDedup_nodes_length (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
    (by omega) (by omega)).symm

theorem prefQueries_length_le {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (prefQueriesL d sk i p).length + (prefQueriesR d sk i p).length ≤ 4 * (spec i).child := by
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  rw [prefQueriesL_length, prefQueriesR_length]
  exact (Nat.add_le_add
    (bDedup_nodes_length_le (h_pref d sk i p) (T_of (h_pref d sk i p) sk) (by omega) (by omega))
    (bDedup_nodes_length_le (h_pref d sk i p) (T_of (h_pref d sk i p) sk) (by omega) (by omega))).trans
    (child_bnds_le i)

def slotShiftEmb (B : Batch Node) (off k : Nat)
    (hle : off + B.nodes.length ≤ k) : B.Pos ↪ Fin k where
  toFun a := ⟨off + a.val, by have := a.isLt; omega⟩
  inj' a1 a2 eq := by
    have : off + a1.val = off + a2.val := congrArg Fin.val eq
    exact Fin.ext (by omega)

theorem out_map_slotShiftEmb_eq {B1 B2 : Batch Node} {off1 off2 k : Nat}
    (eoff : off1 = off2)
    (hle1 : off1 + B1.nodes.length ≤ k) (hle2 : off2 + B2.nodes.length ≤ k)
    (hout : B1.out.map Fin.val = B2.out.map Fin.val) :
    B1.out.toFinset.map (slotShiftEmb B1 off1 k hle1) =
      B2.out.toFinset.map (slotShiftEmb B2 off2 k hle2) := by
  subst eoff
  ext s
  simp only [Finset.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨a1, ha1, rfl⟩
    have hm : a1.val ∈ B1.out.map Fin.val := List.mem_map_of_mem ha1
    rw [hout] at hm
    obtain ⟨a2, ha2, hval⟩ := List.mem_map.mp hm
    refine ⟨a2, ha2, Fin.ext ?_⟩
    show off1 + a2.val = off1 + a1.val
    omega
  · rintro ⟨a2, ha2, rfl⟩
    have hm : a2.val ∈ B2.out.map Fin.val := List.mem_map_of_mem ha2
    rw [← hout] at hm
    obtain ⟨a1, ha1, hval⟩ := List.mem_map.mp hm
    refine ⟨a1, ha1, Fin.ext ?_⟩
    show off1 + a1.val = off1 + a2.val
    omega

theorem prefSlotL_le {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    0 + (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1))).nodes.length ≤ 4 * (spec i).child := by
  have lL := prefQueriesL_length d sk i p
  have := prefQueries_length_le d sk i p
  omega

theorem prefSlotR_le {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1))).nodes.length +
    (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1) + 1)).nodes.length ≤ 4 * (spec i).child := by
  rw [← prefQueriesL_length, ← prefQueriesR_length]
  exact prefQueries_length_le d sk i p

def prefSlotL {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1))).Pos ↪ Fin (4 * (spec i).child) :=
  slotShiftEmb _ 0 _ (prefSlotL_le d sk i p)

def prefSlotR {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (p : PrefixLost d sk i) :
    (bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1) + 1)).Pos ↪ Fin (4 * (spec i).child) :=
  slotShiftEmb _ _ _ (prefSlotR_le d sk i p)

/-- The 411 site draws over `(D_lost d sk → BitVec 256)`. -/
def draws_lost {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site) :
    Draw (D_lost d sk → BitVec 256) i where
  N := 2 ^ 120
  wide := by decide
  addresses := Fintype.card (D_pair d sk i)
  k := 4 * (spec i).child
  maximum := le_rfl
  Prefix := PrefixLost d sk i
  finite := inferInstance
  inhabited := ⟨(fun _ => 0, fun _ => ⟨0, by positivity⟩)⟩
  split := split_lost d sk i
  loc p :=
    extendNodupToEmbedding (card_D_pair_ge d sk i)
      (prefPairIndices d sk i p) (prefPairIndices_nodup d sk i p)
  left p :=
    ((bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1))).out).toFinset.map (prefSlotL d sk i p)
  right p :=
    ((bDedup (h_pref d sk i p) (T_of (h_pref d sk i p) sk)
      (2 * (i.val + 1) + 1)).out).toFinset.map (prefSlotR d sk i p)

/-! ### Alignment of `bDedup` with `draws_lost` and `EmptyRoot` on top miss -/

def nodeProj (nd : Node) : Fin (2 ^ 120) :=
  ⟨nd.toNat % 2 ^ 120, Nat.mod_lt _ (by positivity)⟩

theorem draws_lost_aligned_aux {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (g : D_lost d sk → BitVec 256)
    (h h0 : Hash) (T : List (Node × Node × Node)) (p : PrefixLost d sk i)
    (hh : h = extend (D_lost d sk) ∅ g)
    (hp : p = (split_lost d sk i g).1)
    (hh0 : h0 = h_pref d sk i p)
    (hT : T = T_of h sk) :
    Nonempty (Aligned (draws_lost d sk i) g (siteLabels i)
      (bDedup h T (2 * (i.val + 1))) (bDedup h T (2 * (i.val + 1) + 1))) := by
  have hj1 : 1 ≤ i.val + 1 := by omega
  have hj412 : i.val + 1 < 412 := by have := i.isLt; omega
  have hT0 : T = T_of h0 sk := by
    rw [hT, hh, hh0, hp]
    refine T_of_congr sk fun q hnone => ?_
    exact (h_pref_agree_off_pair d sk i g (by simp [isChildPair, hnone])).symm
  have hag_desc : ∀ q,
      (∃ d', 4 * (i.val + 1) ≤ d' ∧ d' < 824 ∧ scanNode q = some d') → h q = h0 q := by
    intro q ⟨d', hd_lo, _, hsq⟩
    rw [hh, hh0, hp]
    refine (h_pref_agree_off_pair d sk i g ?_).symm
    unfold isChildPair
    rw [hsq]
    have ne1 : d' ≠ 2 * (i.val + 1) := by omega
    have ne2 : d' ≠ 2 * (i.val + 1) + 1 := by omega
    simp [ne1, ne2]
  obtain ⟨eqDQL, eqLenL, eqOutL⟩ :=
    bDedup_prefix_indep (h₁ := h) (h₂ := h0) T hj1 hj412 (Or.inl rfl) hag_desc
  obtain ⟨eqDQR, eqLenR, eqOutR⟩ :=
    bDedup_prefix_indep (h₁ := h) (h₂ := h0) T hj1 hj412 (Or.inr rfl) hag_desc
  have lL0 : (prefQueriesL d sk i p).length = (bDedup h0 T (2 * (i.val + 1))).nodes.length := by
    rw [hT0, hh0]; exact prefQueriesL_length d sk i p
  have lR0 : (prefQueriesR d sk i p).length =
      (bDedup h0 T (2 * (i.val + 1) + 1)).nodes.length := by
    rw [hT0, hh0]; exact prefQueriesR_length d sk i p
  have hsum_le : (bDedup h T (2 * (i.val + 1))).nodes.length +
      (bDedup h T (2 * (i.val + 1) + 1)).nodes.length ≤ 4 * (spec i).child := by
    rw [eqLenL, eqLenR, ← lL0, ← lR0]
    exact prefQueries_length_le d sk i p
  have hleL : 0 + (bDedup h T (2 * (i.val + 1))).nodes.length ≤ 4 * (spec i).child := by omega
  have hleR : (bDedup h0 T (2 * (i.val + 1))).nodes.length +
      (bDedup h T (2 * (i.val + 1) + 1)).nodes.length ≤ 4 * (spec i).child := by
    rw [← eqLenL]; exact hsum_le
  have field_at_query : ∀ (q : Query) (hq_pair : q ∈ D_pair d sk i)
      (s : Fin (4 * (spec i).child)),
      (draws_lost d sk i).loc ((split_lost d sk i g).1) s = ePair d sk i ⟨q, hq_pair⟩ →
      nodeProj (merkleNodeOf (h q)) = (draws_lost d sk i).field g s := by
    intro q hq_pair s hloc
    apply Fin.ext
    unfold Uniform2752.Top.Draw.field draws_lost
    dsimp only
    change (merkleNodeOf (h q)).toNat % 2 ^ 120 =
      ((split_lost d sk i g).2 ((draws_lost d sk i).loc ((split_lost d sk i g).1) s)).val
    rw [hloc, merkleNodeOf_low, split_lost_snd_ePair_val]
    have hq_lost : q ∈ D_lost d sk := (Finset.mem_filter.mp hq_pair).1
    have hh_eq : h q = g ⟨q, hq_lost⟩ := by
      rw [hh, Alias29.Swap.extend_tab]
      simp [Alias29.Swap.tab, hq_lost]
    rw [hh_eq]
  refine ⟨{
    project := nodeProj
    labels := fun _ => rfl
    left := {
      slot := slotShiftEmb (bDedup h T (2 * (i.val + 1))) 0 (4 * (spec i).child) hleL
      reads := by
        intro a
        rw [bDedup_nodes_get h T (by omega) (by omega) a]
        obtain ⟨_, hqa⟩ := bDedup_slotQuery_eq_get h T (by omega) (by omega) a
        have ha_L0 : a.val < (prefQueriesL d sk i p).length := by
          rw [lL0, ← eqLenL]; exact a.isLt
        have hprefL_eq : prefQueriesL d sk i p =
            dedupQueries T (cleanHeap h T) (2 * (i.val + 1)) := by
          unfold prefQueriesL; rw [← hh0, ← hT0, eqDQL]
        have hq_eq : bDedup_slotQuery h T (2 * (i.val + 1)) a =
            (prefQueriesL d sk i p)[a.val]'ha_L0 := by
          simp [hqa, hprefL_eq]
        have hq_pair : bDedup_slotQuery h T (2 * (i.val + 1)) a ∈ D_pair d sk i := by
          rw [hq_eq]
          exact (prefQueries_mem_D_pair d sk i p).1 _ (List.getElem_mem ha_L0)
        refine field_at_query _ hq_pair
          (slotShiftEmb (bDedup h T (2 * (i.val + 1))) 0 (4 * (spec i).child) hleL a) ?_
        rw [← hp]
        have hval_a : (slotShiftEmb (bDedup h T (2 * (i.val + 1))) 0
            (4 * (spec i).child) hleL a).val = a.val := Nat.zero_add a.val
        have hlen_pref : (slotShiftEmb (bDedup h T (2 * (i.val + 1))) 0
            (4 * (spec i).child) hleL a).val < (prefPairIndices d sk i p).length := by
          rw [hval_a]
          unfold prefPairIndices
          rw [List.length_append, mapSub_length]
          exact lt_of_lt_of_le ha_L0 (Nat.le_add_right _ _)
        unfold draws_lost
        dsimp only
        rw [extendNodupToEmbedding_prefix _ _ _ _ hlen_pref]
        have ha_slot : (slotShiftEmb (bDedup h T (2 * (i.val + 1))) 0
            (4 * (spec i).child) hleL a).val < (prefQueriesL d sk i p).length := by
          rwa [hval_a]
        rw [prefPairIndices_getElem_left d sk i p _ ha_slot hlen_pref]
        congr 1
        apply Subtype.ext
        simp [hval_a, hq_eq]
      selected := by
        unfold draws_lost prefSlotL
        dsimp only
        refine out_map_slotShiftEmb_eq rfl _ hleL ?_
        rw [← hp, ← hh0]
        rw [← hT0]
        exact eqOutL.symm
    }
    right := {
      slot := slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
        (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR
      reads := by
        intro b
        rw [bDedup_nodes_get h T (by omega) (by omega) b]
        obtain ⟨_, hqb⟩ := bDedup_slotQuery_eq_get h T (by omega) (by omega) b
        have hb_R0 : b.val < (prefQueriesR d sk i p).length := by
          rw [lR0, ← eqLenR]; exact b.isLt
        have hprefR_eq : prefQueriesR d sk i p =
            dedupQueries T (cleanHeap h T) (2 * (i.val + 1) + 1) := by
          unfold prefQueriesR; rw [← hh0, ← hT0, eqDQR]
        have hq_eq : bDedup_slotQuery h T (2 * (i.val + 1) + 1) b =
            (prefQueriesR d sk i p)[b.val]'hb_R0 := by
          simp [hqb, hprefR_eq]
        have hq_pair : bDedup_slotQuery h T (2 * (i.val + 1) + 1) b ∈ D_pair d sk i := by
          rw [hq_eq]
          exact (prefQueries_mem_D_pair d sk i p).2 _ (List.getElem_mem hb_R0)
        refine field_at_query _ hq_pair
          (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
            (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b) ?_
        rw [← hp]
        have hval_b : (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
            (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b).val =
            (bDedup h0 T (2 * (i.val + 1))).nodes.length + b.val := rfl
        have hlen_pref : (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
            (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b).val <
              (prefPairIndices d sk i p).length := by
          rw [hval_b]
          unfold prefPairIndices
          rw [List.length_append, mapSub_length, mapSub_length, lL0]
          exact Nat.add_lt_add_left hb_R0 _
        unfold draws_lost
        dsimp only
        rw [extendNodupToEmbedding_prefix _ _ _ _ hlen_pref]
        have hge : (prefQueriesL d sk i p).length ≤
            (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
              (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b).val := by
          rw [lL0, hval_b]; exact Nat.le_add_right _ _
        have hsub : (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
            (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b).val -
            (prefQueriesL d sk i p).length = b.val := by
          rw [lL0, hval_b]; omega
        have hk_R0 : (slotShiftEmb (bDedup h T (2 * (i.val + 1) + 1))
            (bDedup h0 T (2 * (i.val + 1))).nodes.length (4 * (spec i).child) hleR b).val -
            (prefQueriesL d sk i p).length < (prefQueriesR d sk i p).length := by
          rwa [hsub]
        rw [prefPairIndices_getElem_right d sk i p _ hge hk_R0 hlen_pref]
        congr 1
        apply Subtype.ext
        simp [hsub, hq_eq]
      selected := by
        unfold draws_lost prefSlotR
        dsimp only
        refine out_map_slotShiftEmb_eq ?_ _ hleR ?_
        · rw [← hp, ← hh0]; rw [← hT0]
        · rw [← hp, ← hh0]; rw [← hT0]; exact eqOutR.symm
    }
    apart := by
      intro a b eq
      have hv : 0 + a.val = (bDedup h0 T (2 * (i.val + 1))).nodes.length + b.val :=
        congrArg Fin.val eq
      have ha : a.val < (bDedup h0 T (2 * (i.val + 1))).nodes.length := eqLenL ▸ a.isLt
      omega
  }⟩

theorem draws_lost_aligned {A : Type} (d : Keygen.Plan A) (sk : SecretKey) (i : Site)
    (g : D_lost d sk → BitVec 256) :
    Nonempty (Aligned (draws_lost d sk i) g (siteLabels i)
      (bDedup (extend (D_lost d sk) ∅ g) (T_of (extend (D_lost d sk) ∅ g) sk) (2 * (i.val + 1)))
      (bDedup (extend (D_lost d sk) ∅ g) (T_of (extend (D_lost d sk) ∅ g) sk)
        (2 * (i.val + 1) + 1))) :=
  draws_lost_aligned_aux d sk i g _ _ _ _ rfl rfl rfl rfl

theorem onMiss_lost {A : Type} (d : Keygen.Plan A) (f : Node × Node → A) (sk : SecretKey)
    (hmodel : d.tree sk = Option.map f <$> Alias29.U2752.Top.root scanFull sk)
    (g : D_lost d sk → BitVec 256)
    (hmiss : evalWithAnswerFn (extend (D_lost d sk) ∅ g) (d.tree sk) = none) :
    EmptyRoot (draws_lost d sk) g := by
  rw [hmodel, evalWithAnswerFn_map, Option.map_eq_none_iff,
    root_scanFull_eq_none_iff] at hmiss
  have hroot_none :
      rootPick (cleanHeap (extend (D_lost d sk) ∅ g)
        (T_of (extend (D_lost d sk) ∅ g) sk)) = none := by
    unfold fullPass at hmiss
    rw [evalWithAnswerFn_bind] at hmiss
    cases hf : evalWithAnswerFn (extend (D_lost d sk) ∅ g)
        (firstPass (T_of (extend (D_lost d sk) ∅ g) sk)) with
    | picked a b =>
      rw [hf, evalWithAnswerFn_pure] at hmiss
      cases hmiss
    | retry x =>
      rw [hf] at hmiss
      rw [← (recover_confluence _ _ hf).2]
      exact hmiss
  exact Pass.emptyRoot
    (bDedup_pass (extend (D_lost d sk) ∅ g) (T_of (extend (D_lost d sk) ∅ g) sk))
    (draws_lost d sk)
    (fun i _ _ => draws_lost_aligned d sk i g)
    ((bDedup_root_miss _ _).mp hroot_none)

/-- The two-pass keygen plan supplies its own finite domain and empty-root draws. -/
theorem keygen_empty_root_witness (sk : SecretKey) :
    ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j),
      footprint (liftM (KeygenTie.plan.lost sk) : OracleComp World Bool) ⊆ D ∧
      (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none →
        EmptyRoot x g) :=
  ⟨D_lost KeygenTie.plan sk, draws_lost KeygenTie.plan sk,
    covers_lost KeygenTie.plan sk,
    onMiss_lost KeygenTie.plan KeygenTie.narrow sk (KeygenTie.model sk)⟩

/-- `Plan.lost_bound` for any plan whose tree is a map of `Top.root scanFull sk`. -/
theorem plan_lost_bound {A : Type} (d : Keygen.Plan A) (f : Node × Node → A) (sk : SecretKey)
    (hmodel : d.tree sk = Option.map f <$> Alias29.U2752.Top.root scanFull sk) :
    Pr[fun l => l = true | withRandomOracle (d.lost sk)] ≤ 717 / 2 ^ 142 :=
  d.lost_bound sk (D_lost d sk) (covers_lost d sk) (draws_lost d sk)
    (onMiss_lost d f sk hmodel)

/-- `Plan.lost_bound` for `KeygenTie.plan` (the narrowed two-pass HT3 keygen plan). -/
theorem keygenTie_lost_bound (sk : SecretKey) :
    Pr[fun l => l = true | withRandomOracle (KeygenTie.plan.lost sk)] ≤ 717 / 2 ^ 142 :=
  plan_lost_bound KeygenTie.plan KeygenTie.narrow sk (KeygenTie.model sk)

def plan_evidence_direct {A : Type} (d : Keygen.Plan A) (f : Node × Node → A)
    (hmodel : ∀ sk, d.tree sk = Option.map f <$> Alias29.U2752.Top.root scanFull sk)
    (s : Submission)
    (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk, m)))
    {Out : Type} (F : Uniform2752.GiveUp.JointSeamAvg.Family s d.lost Out) :
    AverageEvidence s :=
  evidence_direct d s model (D_lost d) (covers_lost d) (draws_lost d)
    (fun sk => onMiss_lost d f sk (hmodel sk)) F

def plan_evidence_split {A : Type} (d : Keygen.Plan A) (f : Node × Node → A)
    (hmodel : ∀ sk, d.tree sk = Option.map f <$> Alias29.U2752.Top.root scanFull sk)
    (s : Submission)
    (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk, m)))
    (cov : ∀ sk m, footprint (liftM (CostBound.joint (d.lost sk)
      (s.run .sign (sk, m))) : OracleComp World _) ⊆ (model sk).queries)
    (early : ∀ sk, (model sk).earlyMass (d.lost sk) ≤ 1 / (2 : ℝ) ^ 389) :
    AverageEvidence s :=
  evidence_split d s model (D_lost d) (covers_lost d) (draws_lost d)
    (fun sk => onMiss_lost d f sk (hmodel sk)) cov early

/-- `Uniform2752KeyFailure.evidence_direct` specialized to `KeygenTie.plan` with the empty-root
draws and `onMiss_lost` discharged. -/
def keygenTie_evidence_direct (s : Submission)
    (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk, m)))
    {Out : Type} (F : Uniform2752.GiveUp.JointSeamAvg.Family s KeygenTie.plan.lost Out) :
    AverageEvidence s :=
  plan_evidence_direct KeygenTie.plan KeygenTie.narrow KeygenTie.model s model F

/-- `Uniform2752KeyFailure.evidence_split` specialized to `KeygenTie.plan` with the empty-root
draws and `onMiss_lost` discharged. -/
def keygenTie_evidence_split (s : Submission)
    (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk, m)))
    (cov : ∀ sk m, footprint (liftM (CostBound.joint (KeygenTie.plan.lost sk)
      (s.run .sign (sk, m))) : OracleComp World _) ⊆ (model sk).queries)
    (early : ∀ sk, (model sk).earlyMass (KeygenTie.plan.lost sk) ≤ 1 / (2 : ℝ) ^ 389) :
    AverageEvidence s :=
  plan_evidence_split KeygenTie.plan KeygenTie.narrow KeygenTie.model s model cov early

#print axioms Alias29.U2752.Top.fullPass_picked
#print axioms Alias29.U2752.Top.open3_fullPass_ok
#print axioms draws_lost_aligned
#print axioms onMiss_lost
#print axioms keygen_empty_root_witness
#print axioms plan_lost_bound
#print axioms keygenTie_lost_bound
#print axioms keygenTie_evidence_direct
#print axioms keygenTie_evidence_split

end
end Alias29.U2752.LostBound
