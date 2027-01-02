import Uniform2752LargeFirstReadRootFibre
import Uniform2752LargeFirstReadRootLimit
import Uniform2752LargeFirstReadRootChoices
import Mathlib.Data.Finset.Max
import Uniform2752LargeSweepSubset
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
    (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)

def rootAt (v : Root X) (u : I → Root X) : Unit ⊕ I → Root X :=
  Sum.elim (fun _ => v) u

include one many in
theorem integrate_product (E : X → X → Prop) (is : List (Unit ⊕ I))
    (nd : is.Nodup) (all : is.toFinset = univ)
    (ok : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, compatible E (unionChoice first site (y,a)) is)
    (F : Finset X → ℚ) (nn : ∀ A, 0 ≤ F A) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      F (univ.biUnion (unionChoice first site (y,a)))) ≤
      integrate E (is.map (rootAt v u)) F := by
  let g := fun z : Y × (I → M) => fee z.1 * ∏ i, w i (z.2 i)
  have bound := integrate_choices E (rootAt v u) (unionChoice first site) g is
    (B ×ˢ Fintype.piFinset D) 1 F nd nn
  rw [all,sum_product,one_mul] at bound
  apply bound
  · intro z hz
    exact ok _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  intro p
  have iff (q : Unit ⊕ I → Prop) : (∀ i ∈ is, q i) ↔ ∀ i, q i :=
    ⟨fun h i => h i (List.mem_toFinset.mp (all.symm ▸ mem_univ i)), fun h i _ => h i⟩
  simp only [iff,g,one_mul]
  rw [combined_fibre,Fintype.prod_sum_type]
  simp [rootAt,one,many]
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

omit [DecidableEq I] [Fintype X] in
theorem union_sites (first : Y → Finset X) (site : I → M → Finset X)
    (y : Y) (a : I → M) :
    univ.biUnion (unionChoice first site (y,a)) =
      first y ∪ univ.biUnion (fun i => site i (a i)) := by
  ext x
  simp [unionChoice,Sum.exists]

/-- Eliminate all selections against the same vector of prices. The list
used by the flat expansion runs from latest to earliest. -/
theorem root_total (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)
    (E : X → X → Prop) (is : List (Unit ⊕ I))
    (nd : is.Nodup) (all : is.toFinset = univ)
    (ok : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, compatible E (unionChoice first site (y,a)) is)
    (common : ∀ i, (u i).edge = v.edge)
    (left right : List (Root X))
    (order : (is.map (rootAt v u)).reverse = left ++ v :: right)
    (b inc P : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ x, finalBase right (fun x => finalBase left b x + inc x) x ≤ P x)
    (ord : ∀ z ∈ left ++ right, selective z P)
    (joint : v.simultaneous P inc) (R : Finset X) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      cappedDirect E b v.edge R (first y ∪ univ.biUnion (fun i => site i (a i)))) ≤
      (left.map Root.H).prod * v.H * (right.map Root.H).prod * plain P R := by
  have nn (A) : 0 ≤ cappedDirect E b v.edge R A := by
    unfold cappedDirect
    split
    · exact sum_nonneg fun f _ => charge_nonneg hb v.hd _ f
    · exact le_rfl
  have eq (z) (hz : z ∈ is.map (rootAt v u)) : z.edge = v.edge := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    cases i with
    | inl => rfl
    | inr i => exact common i
  simp_rw [← union_sites]
  refine (integrate_product B first fee D site w v u one many E is nd all ok _ nn).trans ?_
  apply (flat_le E b v.edge _ hb eq R).trans
  rw [order]
  exact mixed_limit left right v b inc P hb hi price ord joint R
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X I : Type} [DecidableEq I] [Fintype I]

theorem isolate_first (is : List (Unit ⊕ I)) (nd : is.Nodup) (all : is.toFinset = univ)
    (v : Root X) (u : I → Root X) :
    ∃ left right : List (Root X),
      (is.map (rootAt v u)).reverse = left ++ v :: right ∧
      (∀ z ∈ left ++ right, ∃ i, z = u i) ∧
      (∀ f : Root X → ℚ, ((left ++ right).map f).prod = ∏ i, f (u i)) ∧
      (∀ f : Root X → ℚ, ((left ++ right).map f).sum = ∑ i, f (u i)) := by
  have each (i) : i ∈ is.reverse :=
    List.mem_reverse.mpr (List.mem_toFinset.mp (all.symm ▸ mem_univ i))
  obtain ⟨l,r,eq⟩ := List.append_of_mem (each (.inl ()))
  have rev : is.reverse.Nodup := List.nodup_reverse.mpr nd
  rw [eq,List.nodup_append,List.nodup_cons] at rev
  have no : Sum.inl () ∉ l ++ r := by
    intro mem
    rcases List.mem_append.mp mem with h|h
    · exact rev.2.2 _ h _ (List.mem_cons_self ..) rfl
    exact rev.2.1.1 h
  have unique : (l ++ r).Nodup := List.nodup_append.mpr
    ⟨rev.1,rev.2.1.2,fun _ h _ k => rev.2.2 _ h _ (List.mem_cons_of_mem _ k)⟩
  have image : (l ++ r).toFinset = univ.image (Sum.inr : I → Unit ⊕ I) := by
    ext i
    cases i with
    | inl a => cases a; simpa using no
    | inr i =>
      have h := each (.inr i)
      rw [eq] at h
      simpa using h
  refine ⟨l.map (rootAt v u), r.map (rootAt v u),?_,?_,?_,?_⟩
  · rw [← List.map_reverse,eq,List.map_append,List.map_cons]; rfl
  · intro z hz
    rw [← List.map_append] at hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    cases a with
    | inl x => cases x; exact (no ha).elim
    | inr i => exact ⟨i,rfl⟩
  · intro f
    rw [← List.map_append,List.map_map,← List.prod_toFinset _ unique,image,
      prod_image (Function.Injective.injOn Sum.inr_injective)]
    rfl
  · intro f
    rw [← List.map_append,List.map_map,← List.sum_toFinset _ unique,image,
      sum_image (Function.Injective.injOn Sum.inr_injective)]
    rfl
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X I : Type} [DecidableEq I]

theorem newest_first (date : I → ℕ) (inj : Function.Injective date) (S : Finset I) :
    ∃ is : List I, is.Nodup ∧ is.toFinset = S ∧ is.Pairwise (fun i k => date k < date i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨[],by simp⟩
    obtain ⟨i,hi,top⟩ := S.exists_max_image date h
    obtain ⟨is,nd,eq,sorted⟩ := ih (S.erase i) (erase_ssubset hi)
    refine ⟨i :: is,List.nodup_cons.mpr ⟨?_,nd⟩,?_,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
    · intro mem
      exact notMem_erase _ _ (eq ▸ List.mem_toFinset.mpr mem)
    · rw [List.toFinset_cons,eq,insert_erase hi]
    · intro k hk
      have mem := List.mem_toFinset.mpr hk
      rw [eq] at mem
      obtain ⟨ne,hk⟩ := mem_erase.mp mem
      exact lt_of_le_of_ne (top k hk) (fun e => ne (inj e))

variable [DecidableEq X]

theorem compatible_of_dates (E : X → X → Prop) (s : I → Finset X) (date : I → ℕ)
    (is : List I) (sorted : is.Pairwise (fun i k => date k < date i))
    (apart : ∀ i k, date k < date i → Disjoint (s k) (s i))
    (later : ∀ i k, ∀ x ∈ s i, ∀ y ∈ s k, E x y → date i < date k) :
    compatible E s is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp sorted
    rw [compatible]
    refine ⟨disjoint_left.mpr ?_,?_,ih rest⟩
    · intro x hx hy
      obtain ⟨k,hk,mem⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (apart i k (top k (List.mem_toFinset.mp hk))) mem hy
    · intro x hx y hy edge
      rcases mem_union.mp hy with old|same
      · obtain ⟨k,hk,mem⟩ := mem_biUnion.mp old
        exact (top k (List.mem_toFinset.mp hk)).asymm (later i k x hx y mem edge)
      exact lt_irrefl _ (later i i x hx y same edge)
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

/-- Sum a distinguished family and a product of ordinary menus. Incoming
charges are a sum over ordinary dates plus the first-root increment. -/
theorem root_price (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)
    (E : X → X → Prop) (date : Unit ⊕ I → ℕ) (inj : Function.Injective date)
    (geo : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, let s := unionChoice first site (y,a)
      (∀ i k, date k < date i → Disjoint (s k) (s i)) ∧
      (∀ i k, ∀ x ∈ s i, ∀ z ∈ s k, E x z → date i < date k))
    (common : ∀ i, (u i).edge = v.edge)
    (b inc P : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ z, b z + inc z + (∑ i, ∑ x, (u i).a x * (u i).edge x z) ≤ P z)
    (ord : ∀ i, selective (u i) P)
    (joint : v.simultaneous P inc) (R : Finset X) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      cappedDirect E b v.edge R (first y ∪ univ.biUnion (fun i => site i (a i)))) ≤
      v.H * (∏ i, (u i).H) * plain P R := by
  obtain ⟨is,nd,all,sorted⟩ := newest_first date inj univ
  obtain ⟨l,r,eq,mem,mul,add⟩ := isolate_first is nd all v u
  have costs (z) : finalBase r (fun x => finalBase l b x + inc x) z ≤ P z := by
    have h := price z
    have hs := add (fun t => ∑ x, t.a x * t.edge x z)
    rw [List.map_append,List.sum_append] at hs
    rw [← hs] at h
    rw [finalBase_sum,finalBase_sum]
    exact le_trans (le_of_eq (by ac_rfl)) h
  have sel (t) (ht : t ∈ l ++ r) : selective t P := by
    obtain ⟨i,rfl⟩ := mem t ht
    exact ord i
  refine le_trans (root_total B first fee D site w v u one many E is nd all ?_
    common l r eq b inc P hb hi costs sel joint R) ?_
  · intro y hy a ha
    exact compatible_of_dates E _ date is sorted (geo y hy a ha).1 (geo y hy a ha).2
  · have hm := mul Root.H
    rw [List.map_append,List.prod_append] at hm
    rw [← hm]
    exact le_of_eq (by ac_rfl)
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
