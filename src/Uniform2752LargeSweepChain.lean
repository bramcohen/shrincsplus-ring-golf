import Uniform2752LargeSweepProcess
import Uniform2752LargeSweepPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {Y K B : Type} {p : Y → Path} {μ : Y → ℚ}
  {S T : Finset Y} {D t u : ℕ} {M : ℚ}

/-- A weighted bound on each common suffix, with the owner key retained
until the first contact. D is the tape horizon. -/
def TapeCap (p : Y → Path) (μ : Y → ℚ) (key : Y → K) (S : Finset Y)
    (D t : ℕ) (M : ℚ) : Prop :=
  ∀ V ⊆ S, (∀ x ∈ V, ∀ y ∈ V, key x = key y ∧
    ∀ i, t ≤ i → i < D → (p x).dir i = (p y).dir i) →
      (∑ x ∈ V, μ x) * 2^(D-t) ≤ M

theorem tape_group [DecidableEq B] {key : Y → K} (old : TapeCap p μ key S D t M)
    (sub : T ⊆ S) (f : Y → B) (F : Finset B) (mem : ∀ x ∈ T, f x ∈ F)
    (eq : ∀ x ∈ T, ∀ y ∈ T, f x = f y → key x = key y ∧
      ∀ i, t ≤ i → i < D → (p x).dir i = (p y).dir i) :
    (∑ x ∈ T, μ x) * 2^(D-t) ≤ F.card * M := by
  rw [← sum_fiberwise_of_maps_to mem μ,sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b _ => old _ ((filter_subset _ _).trans sub) ?_
  intro x hx y hy
  exact eq x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem tape_advance [DecidableEq B] {key : Y → K} (old : TapeCap p μ key S D t M)
    (sub : T ⊆ S) (tu : t ≤ u) (ud : u ≤ D)
    (f : Y → B) (F : Finset B) (mem : ∀ x ∈ T, f x ∈ F)
    (eq : ∀ x ∈ T, ∀ y ∈ T, f x = f y → key x = key y ∧
      ∀ i, t ≤ i → i < u → (p x).dir i = (p y).dir i) :
    TapeCap p μ (fun _ => ()) T D u (M * (F.card / (2:ℚ)^(u-t))) := by
  intro V hv same
  have h := tape_group old (hv.trans sub) f F (fun x hx => mem x (hv hx)) (by
    intro x hx y hy e
    obtain ⟨k,h⟩ := eq x (hv hx) y (hv hy) e
    refine ⟨k,fun i hi il => ?_⟩
    by_cases before : i < u
    · exact h i hi before
    · exact (same x hx y hy).2 i (by omega) il)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show D-u+(u-t)=D-t by omega,mul_comm M]
  exact h

theorem tape_total (old : TapeCap p μ (fun _ => ()) S D t M) :
    ∑ x ∈ S, μ x ≤ M := by
  have h := tape_group old (Finset.Subset.refl S) (fun x => read (p x) t (D-t)) univ
    (fun _ _ => mem_univ _) (by
      intro x _ y _ e
      refine ⟨rfl,fun i hi il => ?_⟩
      have j := congrFun e (⟨i-t,by omega⟩ : Fin (D-t))
      change (p x).dir (t+(i-t)) = (p y).dir (t+(i-t)) at j; simpa only [show t+(i-t)=i by omega] using j)
  rw [card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ M] at h
  exact le_of_mul_le_mul_right h (by positivity)
variable {Y : Type} {p : Y → Path} {μ : Y → ℚ} {S T : Finset Y} {D u : ℕ} {M : ℚ}

theorem tape_leg (d : Leg) (old : TapeCap p μ (fun _ => ()) S D d.finish M)
    (sub : T ⊆ S) (live : d.live) (su : d.start ≤ u) (ud : u ≤ D)
    (src : ∀ x ∈ T, ((p x).site d.finish).val = d.src)
    (dst : ∀ x ∈ T, ((p x).site d.start).val = d.dst)
    (fixed : ∀ x ∈ T, ∀ y ∈ T, ∀ i, d.start ≤ i → i < u → (p x).dir i = (p y).dir i) :
    TapeCap p μ (fun _ => ()) T D u (M * (d.mass / 2^(u-d.start))) := by
  have pos : d.finish < d.start := live
  rw [Leg.mass,if_pos live,← div_mul_eq_div_div]
  let f := fun x => read (p x) d.finish (d.start-d.finish)
  have mem (x) (hx : x ∈ T) : f x ∈ fiber d.src (d.start-d.finish) d.dst := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := position (p x) d.finish (d.start-d.finish)
    rw [Nat.add_sub_of_le pos.le,src x hx,dst x hx] at h
    exact h.symm
  have h := tape_advance old sub (show d.finish ≤ u by omega) ud f _ mem (by
    intro x hx y hy eq
    refine ⟨rfl,fun i hi hu => ?_⟩
    by_cases before : i < d.start
    · have a := congrFun eq (⟨i-d.finish,by omega⟩ : Fin (d.start-d.finish))
      change (p x).dir (d.finish+(i-d.finish)) = (p y).dir (d.finish+(i-d.finish)) at a; simpa only [show d.finish+(i-d.finish)=i by omega] using a
    · exact fixed x hx y hy i (by omega) hu)
  rw [← pow_add,show d.start-d.finish+(u-d.start)=u-d.finish by omega]
  exact h
variable {Y : Type} {p : Y → Path} {μ : Y → ℚ} {S T : Finset Y}
  {D u n width omitSite dst : ℕ} {M : ℚ}

theorem tape_first (owner : Y → Fin width) (old : TapeCap p μ owner S D 0 M)
    (sub : T ⊆ S) (nu : n ≤ u) (ud : u ≤ D)
    (src : ∀ x ∈ T, ((p x).site 0).val = (owner x).val)
    (off : ∀ x ∈ T, (owner x).val ≠ omitSite)
    (arrive : ∀ x ∈ T, ((p x).site n).val = dst)
    (fixed : ∀ x ∈ T, ∀ y ∈ T, ∀ i, n ≤ i → i < u → (p x).dir i = (p y).dir i) :
    TapeCap p μ (fun _ => ()) T D u
      (M * ((firstFiber width n omitSite dst).card / (2:ℚ)^u)) := by
  let f := fun x => (owner x,read (p x) 0 n)
  have mem (x) (hx : x ∈ T) : f x ∈ firstFiber width n omitSite dst := by
    refine mem_filter.mpr ⟨mem_univ _,off x hx,?_⟩
    have h := position (p x) 0 n
    rw [zero_add,src x hx,arrive x hx] at h
    exact h.symm
  exact tape_advance old sub (Nat.zero_le u) ud f _ mem (by
    intro x hx y hy eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    refine ⟨a,fun i _ hu => ?_⟩
    by_cases before : i < n
    · have e := congrFun b (⟨i,before⟩ : Fin n)
      change (p x).dir (0+i) = (p y).dir (0+i) at e
      simpa only [zero_add] using e
    · exact fixed x hx y hy i (by omega) hu)

theorem tape_initial {K : Type} (key : Y → K) (hM : 0 ≤ M)
    (bound : ∀ x ∈ S, μ x * 2^D ≤ M)
    (unique : ∀ x ∈ S, ∀ y ∈ S, key x = key y →
      (∀ i, i < D → (p x).dir i = (p y).dir i) → x = y) :
    TapeCap p μ key S D 0 M := by
  intro V sub eq
  rw [Nat.sub_zero]
  by_cases h : V.Nonempty
  · obtain ⟨x,hx⟩ := h
    have single : V = {x} := by
      refine Subset.antisymm (fun y hy => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hx)
      exact unique y (sub hy) x (sub hx) (eq y hy x hx).1
        (fun i => (eq y hy x hx).2 i (Nat.zero_le i))
    rw [single,sum_singleton]
    exact bound x (sub hx)
  · simpa [not_nonempty_iff_eq_empty.mp h] using hM
end
noncomputable section
set_option autoImplicit false
open Finset
variable {S L X Y : Type} [Fintype L]

/-- Weight of one specified sequence of label choices. -/
def pathPrice : {n : ℕ} → (Fin n → Contact S L X) → S → (Fin n → L) → ℚ
  | 0, _, _, _ => 1
  | _+1, v, s, f => (v 0).cost s (f 0) *
      pathPrice (fun i => v i.succ) ((v 0).next s (f 0)) (fun i => f i.succ)

theorem assignments_eq {n : ℕ} (v : Fin n → Contact S L X) (s : S) :
    assignments (List.ofFn v) s = ∑ f : Fin n → L, pathPrice v s f := by
  induction n generalizing s with
  | zero => simp [assignments,pathPrice]
  | succ n ih =>
    rw [List.ofFn_succ,assignments,← Equiv.sum_comp
      (Fin.consEquiv (fun _ : Fin (n+1) => L)) (pathPrice v s),Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    change _ = pathPrice v s (Fin.cons l f)
    rw [pathPrice]
    simp only [Fin.cons_zero,Fin.cons_succ]

/-- One outcome may have many label witnesses. No independence between
the witness events is needed for this sum. -/
theorem assignments_cover {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset Y) (w : Y → ℚ) (C : (Fin n → L) → Finset Y)
    (hw : ∀ y, 0 ≤ w y) (hit : ∀ y ∈ I, ∃ f, y ∈ C f)
    (price : ∀ f, ∑ y ∈ C f, w y ≤ pathPrice v s f) :
    ∑ y ∈ I, w y ≤ assignments (List.ofFn v) s := by
  classical
  rw [assignments_eq]
  calc
    _ ≤ ∑ y ∈ I, ∑ f : Fin n → L, if y ∈ C f then w y else 0 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨f,hf⟩ := hit y hy
      exact le_trans (le_of_eq (if_pos hf).symm) (single_le_sum
        (f := fun g => if y ∈ C g then w y else 0)
        (fun g _ => by split <;> simp [hw]) (mem_univ f))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun f _ => le_trans ?_ (price f)
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
        (fun y _ _ => hw y)
variable {S L X Y : Type} [Fintype L] [DecidableEq L]

def labelPrice : {n : ℕ} → (Fin n → Contact S L X) → S → (Fin n → L) → L → ℚ
  | 0, _, _, _, _ => 1
  | _+1, v, s, f, l => (if l = f 0 then (v 0).cost s l else 1) *
      labelPrice (fun i => v i.succ) ((v 0).next s (f 0)) (fun i => f i.succ) l

theorem path_factor {n : ℕ} (v : Fin n → Contact S L X) (s : S) (f : Fin n → L) :
    pathPrice v s f = ∏ l, labelPrice v s f l := by
  induction n generalizing s with
  | zero => simp [pathPrice,labelPrice]
  | succ n ih =>
    rw [pathPrice,ih]
    simp only [labelPrice,prod_mul_distrib]
    simp

theorem fixed_labels [Fintype Y] {n : ℕ} (v : Fin n → Contact S L X)
    (s : S) (f : Fin n → L) (μ : L → Y → ℚ) (W : L → Finset Y)
    (hμ : ∀ l y, 0 ≤ μ l y)
    (cost : ∀ l, ∑ y ∈ W l, μ l y ≤ labelPrice v s f l) :
    ∑ a ∈ Fintype.piFinset W, ∏ l, μ l (a l) ≤ pathPrice v s f := by
  rw [path_factor,← prod_univ_sum W μ]
  exact prod_le_prod (fun l _ => sum_nonneg fun y _ => hμ l y) (fun l _ => cost l)

/-- Each label is sampled independently. All uses of a fixed label
are constrained together by one set of possible tapes. -/
theorem labels_cover [Fintype Y] {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset (L → Y)) (μ : L → Y → ℚ) (W : (Fin n → L) → L → Finset Y)
    (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ a ∈ I, ∃ f, ∀ l, a l ∈ W f l)
    (cost : ∀ f l, ∑ y ∈ W f l, μ l y ≤ labelPrice v s f l) :
    ∑ a ∈ I, ∏ l, μ l (a l) ≤ assignments (List.ofFn v) s := by
  apply assignments_cover v s I _ (fun f => Fintype.piFinset (W f))
    (fun a => prod_nonneg fun l _ => hμ l _) _ (fun f => fixed_labels v s f μ (W f) hμ (cost f))
  intro a ha
  obtain ⟨f,hf⟩ := hit a ha
  exact ⟨f,Fintype.mem_piFinset.mpr hf⟩
end
noncomputable section
set_option autoImplicit false
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {Y : Type} {p : Y → Path} {μ : Y → ℚ} {S : Finset Y}
  {D u : ℕ} {M : ℚ}

/-- Chronologically adjacent prescriptions for one label. The next
departure is the end of the fixed bits following this arrival. -/
structure Hop where
  leg : Leg
  stop : ℕ

def Hop.price (a : Hop) := a.leg.mass / 2^(a.stop-a.leg.start)

def followsTape (p : Y → Path) (S : Finset Y) (D : ℕ) : ℕ → List Hop → Prop
  | _, [] => True
  | t, a :: rest =>
    a.leg.finish = t ∧ a.leg.live ∧ a.leg.start ≤ a.stop ∧ a.stop ≤ D ∧
    (∀ x ∈ S, ((p x).site a.leg.finish).val = a.leg.src) ∧
    (∀ x ∈ S, ((p x).site a.leg.start).val = a.leg.dst) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, a.leg.start ≤ i → i < a.stop →
      (p x).dir i = (p y).dir i) ∧ followsTape p S D a.stop rest

theorem chain_price (as : List Hop) (old : TapeCap p μ (fun _ => ()) S D u M)
    (ok : followsTape p S D u as) :
    ∑ x ∈ S, μ x ≤ M * (as.map Hop.price).prod := by
  induction as generalizing u M with
  | nil => simpa using tape_total old
  | cons a rest ih =>
    rw [followsTape] at ok
    obtain ⟨rfl,live,arrive,stop,src,dst,fix,tail⟩ := ok
    rw [List.map_cons,List.prod_cons,← mul_assoc]
    exact ih (tape_leg a.leg old (Finset.Subset.refl S) live arrive stop src dst fix) tail
variable {S L X Y : Type} [Fintype L] [DecidableEq L] [Fintype Y]

/-- A label can be unused, impossible, or have a first prescription
followed by a list of transitions constrained on that same tape. -/
def witnessed (p : Y → Path) (μ : Y → ℚ) (W : Finset Y) (D : ℕ) (c : ℚ) :=
  (W = ∅ ∧ 0 ≤ c) ∨
  ∃ t M hs, t ≤ D ∧ TapeCap p μ (fun _ => ()) W D t M ∧ followsTape p W D t hs ∧
    M * (hs.map Hop.price).prod ≤ c

theorem witnessed_mass {p : Y → Path} {μ : Y → ℚ} {W : Finset Y} {D : ℕ} {c : ℚ}
    (h : witnessed p μ W D c) : ∑ x ∈ W, μ x ≤ c := by
  rcases h with ⟨rfl,hc⟩ | ⟨t,M,hs,_,cap,ok,le⟩
  · simpa using hc
  · exact (chain_price hs cap ok).trans le

/-- Guard-tested labels stop before the column bit at turn 44.
Other labels may supply a complete marker at date 45. -/
def tapeHorizon (tested : Bool) : ℕ := if tested then 44 else 45

theorem witnessed_labels {n : ℕ} (v : Fin n → Contact S L X) (s : S)
    (I : Finset (L → Y)) (μ : L → Y → ℚ) (W : (Fin n → L) → L → Finset Y)
    (p : L → Y → Path) (tested : (Fin n → L) → L → Bool) (hμ : ∀ l y, 0 ≤ μ l y)
    (hit : ∀ a ∈ I, ∃ f, ∀ l, a l ∈ W f l)
    (cost : ∀ f l, witnessed (p l) (μ l) (W f l)
      (tapeHorizon (tested f l)) (labelPrice v s f l)) :
    ∑ a ∈ I, ∏ l, μ l (a l) ≤ assignments (List.ofFn v) s :=
  labels_cover v s I μ W hμ hit (fun f l => witnessed_mass (cost f l))
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
