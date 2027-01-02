import Uniform2752LargeFirstFixed
import Uniform2752LargeFirstGate
import Uniform2752LargeFirstRow
import Uniform2752LargeFirstLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000

def past (extra : Bool) (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints false extra).filter (· < e)).sup id
theorem first_bracket_iff {extra : Bool} {e m : ℕ} (he : e ∈ MiddleBand.endpoints false extra) :
    MiddleBand.bracket (MiddleBand.endpoints false extra) m e ↔
      m ≤ e ∧ (e = 1 ∨ past extra e < m) := by
  have first : 1 ∈ MiddleBand.endpoints false extra := by simp [MiddleBand.endpoints]
  have pos : ∀ f ∈ MiddleBand.endpoints false extra, 1 ≤ f := by
    intro f hf
    cases extra <;> simp [MiddleBand.endpoints] at hf <;> omega
  constructor
  · rintro ⟨h,least⟩
    refine ⟨h,?_⟩
    by_cases h1 : e = 1
    · exact Or.inl h1
    right
    have hm : 0 < m := by
      have := pos e he
      by_contra! z
      have := least 1 first (by omega)
      omega
    suffices past extra e ≤ m - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro f hf
    obtain ⟨mem,lt⟩ := mem_filter.mp hf
    change f ≤ m - 1
    by_contra! gt
    exact (not_le.mpr lt) (least f mem (by omega))
  · rintro ⟨h,one | gt⟩
    · exact ⟨h,fun f hf _ => one.le.trans (pos f hf)⟩
    refine ⟨h,fun f hf mf => ?_⟩
    by_contra! lt
    have le : f ≤ past extra e := Finset.le_sup (f := id) (mem_filter.mpr ⟨hf,lt⟩)
    omega


def localCap (k : Fin 3) (e : ℕ) (z : Fin 11) (i j : Fin 34 × Fin 8) (u : Fin 15) :=
  z.val < 9 → i.1.val + u.val - j.1.val -
    (if k.val = 0 ∧ z.val = 0 then 2 else 0) ≤ e

theorem within_iff (k : Fin 3) (e : ℕ) (t : Timeline) :
    within (localCap k e) t.state t.arrivals ↔ univ.sup (t.adjust k) ≤ e := by
  rw [Finset.sup_le_iff]
  constructor
  · intro h z _
    exact h ⟨z.val,by omega⟩ z.isLt
  · intro h z hz
    exact h ⟨z.val,hz⟩ (mem_univ _)

abbrev Flow := Fin 11 → Pieces FirstState (Fin 15)

/-- At both limits use the same prices. Only the allowed exits change. -/
def FiltersAt (k : Fin 3) (B : Flow) (b : Bool) (e : ℕ) :=
  ∀ z i j u,
    (B z).x b i j u = (if localCap k e z i j u then (B z).x true i j u else 0) ∧
    (B z).y b i j u = (if localCap k e z i j u then (B z).y true i j u else 0)

def pathBill (k : Fin 3) (q : ℕ) (B : Flow) (b : Bool) (g : FirstState → ℚ)
    (n : ℚ) (t : Timeline) :=
  historyCost b (firstMass k q) g n B t.state t.arrivals

theorem filtered_bill {k : Fin 3} {B : Flow} {b : Bool} {e : ℕ} (h : FiltersAt k B b e)
    (q : ℕ) (g : FirstState → ℚ) (n : ℚ) (t : Timeline) :
    pathBill k q B b g n t =
      @ite ℚ (univ.sup (t.adjust k) ≤ e) (Classical.propDecidable _) (pathBill k q B true g n t) 0 := by
  have hf := filter_cost (firstMass k q) g n B b true (localCap k e)
    (fun z i j u => (h z i j u).1) (fun z i j u => (h z i j u).2) t.state t.arrivals
  rw [within_iff] at hf
  exact hf

theorem bill_cut {k : Fin 3} {q e : ℕ} {B : Flow}
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (g : FirstState → ℚ) (n : ℚ) (t : Timeline) :
    pathBill k q B true g n t - (if e = 1 then 0 else pathBill k q B false g n t) =
      if admissible k q e t then pathBill k q B true g n t else 0 := by
  by_cases h : (t.state 0).2 = 0
  · have hdiff := cut_diff _ _ (decide (e = 1)) _ _
      (filtered_bill down q g n t) (filtered_bill up q g n t)
    simpa only [admissible,h,true_and,first_bracket_iff he,decide_eq_true_eq,not_le] using hdiff
  · have z : firstMass k q (t.state 0) = 0 := by simp [firstMass,h]
    simp [admissible,h,pathBill,historyCost,z]

def pathEquiv : ((Fin 12 → FirstState) × (Fin 11 → Fin 15)) ≃ Timeline where
  toFun p := ⟨p.1,p.2⟩
  invFun t := (t.state,t.arrivals)
  left_inv _ := rfl
  right_inv _ := rfl

theorem path_total (k : Fin 3) (q : ℕ) (B : Flow) (b : Bool) (g : FirstState → ℚ)
    (n : ℚ) :
    ∑ t, pathBill k q B b g n t =
      exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) b := by
  rw [← Equiv.sum_comp pathEquiv (pathBill k q B b g n),Fintype.sum_prod_type]
  exact history_sum _ _ _ _ _

theorem path_difference {k : Fin 3} {q e : ℕ} {B : Flow}
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (g : FirstState → ℚ) (n : ℚ) :
    ∑ t ∈ univ.filter (admissible k q e), pathBill k q B true g n t =
      exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) true -
      if e = 1 then 0 else exactMarked (firstMass k q) g n (List.ofFn fun i => (B i).block) false := by
  rw [sum_filter]
  simp only [← bill_cut he up down, sum_sub_distrib]
  by_cases h : e = 1 <;> simp [h,path_total]

theorem row_difference {j : ℕ} (row : FirstRow j) (k : Fin 3) (q e : ℕ) :
    let levels := pack row.pre row.head row.tail
    row.cost k q e = exactMarked (firstMass k q) row.terminal row.normal levels true -
      if e = 1 then 0 else exactMarked (firstMass k q) row.terminal row.normal levels false := by
  by_cases h : e = 1 <;>
    simp only [FirstRow.cost,exactMarked,unpack,h,if_true,if_false,sub_zero,mul_sub,sum_sub_distrib]

theorem fixed_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q))
    (row : FirstRow j) (B : Flow)
    (levels : (List.ofFn fun i => (B i).block) = pack row.pre row.head row.tail)
    (up : FiltersAt k B true e) (down : FiltersAt k B false (past (fourth k q) e))
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q B true row.terminal row.normal t) :
    FirstCover.value P k e j b ≤ row.cost k q e := by
  rw [split_value,row_difference,← levels,← path_difference he up down]
  exact sum_le_sum fun t ht => contact t (mem_filter.mp ht).2
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

structure Entry where
  pay : FirstState → FirstState → Fin 15 → ℚ
  pos : ∀ i j u, 0 ≤ pay i j u

namespace Entry
variable (T : Entry) (k : Fin 3) (z : Fin 11) (p e : ℕ)

def cut (high : Bool) (i j : FirstState) (u : Fin 15) : ℚ :=
  if localCap k e z i j u ∧ (high = true ∨ localCap k p z i j u)
  then T.pay i j u else 0

def layer : Layer FirstState where
  common i j := ∑ u, T.cut k z p e false i j u
  extra i j := ∑ u, if localCap k p z i j u then 0 else T.cut k z p e true i j u
  common_nonneg i j := sum_nonneg fun u _ => by
    unfold cut
    split
    · exact T.pos i j u
    · exact le_rfl
  extra_nonneg i j := sum_nonneg fun u _ => by
    unfold cut
    split_ifs <;> first | exact le_rfl | exact T.pos i j u

theorem layer_sum (b : Bool) (i j : FirstState) :
    ∑ u, T.cut k z p e b i j u = matrix (T.layer k z p e) b i j := by
  cases b
  · simp [matrix,layer]
  · simp only [matrix,layer,if_true,← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases a : localCap k p z i j u <;> simp [cut,a]

theorem cut_test (b : Bool) (i j : FirstState) (u : Fin 15) :
    T.cut k z p e b i j u =
      if localCap k (if b then e else p) z i j u then T.cut k z p e true i j u else 0 := by
  cases b <;> by_cases a : localCap k p z i j u <;>
    by_cases c : localCap k e z i j u <;> simp [cut,a,c]
end Entry

def buildPiece (k : Fin 3) (z : Fin 11) (p e : ℕ) (x y : Entry) : Pieces FirstState (Fin 15) where
  block := ⟨x.layer k z p e,y.layer k z p e⟩
  x := x.cut k z p e
  y := y.cut k z p e
  normal := x.layer_sum k z p e
  changed := y.layer_sum k z p e

theorem built_filters (k : Fin 3) (p e : ℕ) (x y : Fin 11 → Entry) (b : Bool) :
    FiltersAt k (fun z => buildPiece k z p e (x z) (y z)) b (if b then e else p) :=
  fun z i j u => ⟨(x z).cut_test k z p e b i j u,(y z).cut_test k z p e b i j u⟩
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

def emptyEntry : Entry := ⟨fun _ _ _ => 0,fun _ _ _ => le_rfl⟩

theorem empty_layer (k : Fin 3) (z : Fin 11) (p e : ℕ) (x : Entry) :
    (buildPiece k z p e x emptyEntry).block = unmarked (x.layer k z p e) := by
  simp [buildPiece,unmarked,Entry.layer,Entry.cut,emptyEntry]

structure Inputs where
  x : Fin 11 → Entry
  y : Fin 11 → Entry
  normal : ℚ
  nonneg : 0 ≤ normal
  guard : Bool → Fin 34 → ℚ

namespace Inputs
variable (A : Inputs) (k : Fin 3) (j p e : ℕ)

def changeAt (z : Fin 11) := if z.val < (j+1)/4 then emptyEntry else A.y z

def pieces : Flow := fun z => buildPiece k z p e (A.x z) (A.changeAt j z)

def levels := List.ofFn fun i => (A.pieces k j p e i).block

theorem length_levels : (A.levels k j p e).length = 11 := by simp [levels]

theorem prefix_levels :
    (((A.levels k j p e).take ((j+1)/4)).map Marked.plain).map unmarked =
      (A.levels k j p e).take ((j+1)/4) := by
  rw [List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro n hn ht
  have h := ht
  rw [List.length_take,A.length_levels] at h
  have lt : n < (j+1)/4 := by omega
  simp only [List.getElem_map,List.getElem_take,levels,List.getElem_ofFn,
    Function.comp_apply,pieces,changeAt,if_pos lt,empty_layer]
  rfl

def makeRow (hj : j < 36) : FirstRow j where
  pre := ((A.levels k j p e).take ((j+1)/4)).map Marked.plain
  head := (A.levels k j p e)[(j+1)/4]'(by rw [A.length_levels];omega)
  tail := (A.levels k j p e).drop ((j+1)/4+1)
  splitAt := by rw [List.length_map,List.length_take,A.length_levels];omega
  blocks := by rw [List.length_map,List.length_take,List.length_drop,A.length_levels];omega
  normal := A.normal
  normal_nonneg := A.nonneg
  guard := A.guard

theorem packed (hj : j < 36) :
    let r := A.makeRow k j p e hj
    A.levels k j p e = pack r.pre r.head r.tail := by
  simp only [makeRow,pack,A.prefix_levels]
  rw [← List.drop_eq_getElem_cons (by rw [A.length_levels];omega),List.take_append_drop]

end Inputs

theorem built_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36) (A : Inputs)
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q (A.pieces k j (past (fourth k q) e) e) true
        (fun i => A.guard (decide (4 ≤ i.2.val)) i.1) A.normal t) :
    FirstCover.value P k e j b ≤ (A.makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  let p := past (fourth k q) e
  exact fixed_contact P b he _ (A.pieces k j p e) (A.packed k j p e hj)
    (built_filters k p e A.x (A.changeAt j) true)
    (built_filters k p e A.x (A.changeAt j) false) contact
end
noncomputable section
open Finset Contacts Paths Batch SweepMatrix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000

structure Slots where
  law : Law
  cost : Fin 4 → ℚ
  free : Fin 4 → ℚ
  force : Fin 4 → ℚ
  cost0 : ∀ i, 0 ≤ cost i
  free0 : ∀ i, 0 ≤ free i
  force0 : ∀ i, 0 ≤ force i

namespace Slots

def pass (j : ℕ) (z : Fin 11) (D : Miss) (i h : FirstState) :=
  (∀ a : Fin 4, 4*z.val+a.val = j → a ∈ D) ∧
  h.2.val = (2*i.2.val + (decide (∃ a ∈ D, j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35)).toNat) % 8

def weight (s : Slots) (D : Miss) := ∏ a ∈ D, s.cost a

def freeWeight (s : Slots) (D : Miss) :=
  ∑ a : Fin 4, s.free a * s.weight (D.erase a)

theorem weight0 (s : Slots) (D : Miss) : 0 ≤ s.weight D :=
  prod_nonneg fun a _ => s.cost0 a

theorem freeWeight0 (s : Slots) (D : Miss) : 0 ≤ s.freeWeight D :=
  sum_nonneg fun a _ => mul_nonneg (s.free0 a) (s.weight0 _)

def ordinary (s : Slots) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ D : Miss, if pass j z D i h then
    s.law.pay none i h m D * s.weight D else 0
  pos i h m := sum_nonneg fun D _ => by
    split
    · exact mul_nonneg (s.law.nonneg ..) (s.weight0 D)
    · exact le_rfl

def modified (s : Slots) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ D : Miss, if pass j z D i h then
    s.law.pay none i h m D * s.freeWeight D +
    ∑ a ∈ s.law.support, s.force a * (s.law.pay (some a) i h m D * s.weight D)
    else 0
  pos i h m := sum_nonneg fun D _ => by
    split
    · exact add_nonneg (mul_nonneg (s.law.nonneg ..) (s.freeWeight0 D))
        (sum_nonneg fun a _ => mul_nonneg (s.force0 a) (mul_nonneg (s.law.nonneg ..) (s.weight0 D)))
    · exact le_rfl

theorem force_free (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) :
    (s.modified j z).pay i h 0 = ∑ D : Miss, if pass j z D i h then
      s.law.pay none i h 0 D * s.freeWeight D else 0 := by
  simp [modified,Law.force_zero]

end Slots

def rawMask (no : ℕ → Prop) (z : Fin 11) : Miss :=
  univ.filter fun a => no (4*z.val+a.val)

theorem mask_pass (no : ℕ → Prop) (j : ℕ) (miss : no j) (z : Fin 11)
    (i h : FirstState) (act : ℕ → Bool)
    (eq : ∀ t, act t = decide (∃ a : Fin 4, j < 4*t+a.val ∧ 4*t+a.val ≤ 35 ∧ no (4*t+a.val)))
    (step : h.2.val = (2*i.2.val + (act z.val).toNat) % 8) :
    Slots.pass j z (rawMask no z) i h := by
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,ha.symm ▸ miss⟩,?_⟩
  have test : act z.val = decide (∃ a ∈ rawMask no z,
      j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35) := by
    rw [eq]
    simp [rawMask,and_comm,and_left_comm,and_assoc]
  rw [← test]
  exact step

theorem physical_mask {q : ℕ} {k : Fin 3} {a : Bucket q} {r : Ticket} {j : ℕ}
    (hit : prefixOK k j a r) (z : Fin 11) :
    Slots.pass j z (rawMask (unpaid k a r) z)
      ((tapeRecord k a r j).state z.castSucc) ((tapeRecord k a r j).state z.succ) :=
  mask_pass _ _ (first_unpaid hit) z _ _ (activity k a r j) (fun _ => rfl)
    (record_flags (boundaryCount k a r) (arrivals11 (MiddleBand.physical k q) a r)
      (activity k a r j) z)

def inputsOf (j : ℕ) (slots : Fin 11 → Slots) (normal : ℚ) (hn : 0 ≤ normal)
    (guard : Bool → Fin 34 → ℚ) : Inputs where
  x z := (slots z).ordinary j z
  y z := (slots z).modified j z
  normal := normal
  nonneg := hn
  guard := guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
