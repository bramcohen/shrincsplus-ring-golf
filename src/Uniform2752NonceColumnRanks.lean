import ReaderPhysicalChoice2752
import Uniform2752NonceVectorView
import Uniform2752NonceExtract

/-! See NonceOrderedRanks2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open Installed.Supplier (Cache VariableSlot)
open Physical (Slot)

def column {p : P} {t : Fin 6} (S : Finset (Rank p t)) (v : Rank p t → Alphabet) :=
  (S.sort (· ≤ ·)).map (fun i => wireLabel (v i))

theorem columnIndex {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) :
    ∃ e : Fin (column S v).length ↪ Rank p t,
      ∀ j, e j ∈ S ∧ (column S v).get j = wireLabel (v (e j)) := by
  let l := S.sort (· ≤ ·)
  let castIdx : Fin (column S v).length → Fin l.length :=
    fun i => ⟨i.val,by simpa only [l,column,List.length_map] using i.isLt⟩
  let e : Fin (column S v).length ↪ Rank p t :=
    ⟨fun i => l.get (castIdx i),by
      intro i j eq
      have h : castIdx i = castIdx j :=
        List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·)) eq
      exact Fin.ext (congrArg Fin.val h)⟩
  refine ⟨e,fun i => ⟨(Finset.mem_sort _).mp (List.get_mem l (castIdx i)),?_⟩⟩
  simp only [column,List.get_eq_getElem,List.getElem_map]
  rfl

theorem column_length_le {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) : (column S v).length ≤ 25 := by
  obtain ⟨e, _⟩ := columnIndex S v
  have size : (column S v).length ≤ (width p).length t := by
    simpa only [Rank, Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  have cap (w : Width) (r : Fin 6) : w.length r ≤ 25 := by
    revert r
    cases w <;> decide +kernel
  exact size.trans (cap (width p) t)

/-- Replacing the chosen rank by an allowed label preserves distinctness and the exclusion set. -/
theorem column_update_excluded {p : P} {t : Fin 6} (S : Finset (Rank p t))
    (v : Rank p t → Alphabet) (i : Rank p t) (hi : i ∈ S) (w : Alphabet)
    (nodup : (column S v).Nodup)
    (allowed : wireLabel w ∉ (column S v).toFinset.erase (wireLabel (v i))) :
    (column S (Function.update v i w)).Nodup ∧
      (column S (Function.update v i w)).toFinset.erase (wireLabel w) =
        (column S v).toFinset.erase (wireLabel (v i)) := by
  have memcol (f : Rank p t → Alphabet) (a : Lab) :
      a ∈ (column S f).toFinset ↔ ∃ j ∈ S, wireLabel (f j) = a := by
    simp only [List.mem_toFinset, column, List.mem_map, Finset.mem_sort]
  have injective {j k : Rank p t} (hj : j ∈ S) (hk : k ∈ S)
      (eq : wireLabel (v j) = wireLabel (v k)) : j = k := by
    unfold column at nodup
    exact List.inj_on_of_nodup_map nodup ((Finset.mem_sort _).mpr hj) ((Finset.mem_sort _).mpr hk) eq
  have other {j : Rank p t} (hj : j ∈ S) (ji : j ≠ i) :
      wireLabel (v j) ∈ (column S v).toFinset.erase (wireLabel (v i)) :=
    Finset.mem_erase.mpr ⟨fun eq => ji (injective hj hi eq), (memcol v _).mpr ⟨j, hj, rfl⟩⟩
  constructor
  · unfold column
    refine (List.nodup_map_iff_inj_on (S.sort_nodup (· ≤ ·))).mpr ?_
    intro j hj k hk eq
    have hjS := (Finset.mem_sort _).mp hj
    have hkS := (Finset.mem_sort _).mp hk
    by_cases ji : j = i <;> by_cases ki : k = i
    · exact ji.trans ki.symm
    · rw [ji, Function.update_self, Function.update_of_ne ki] at eq
      exact (allowed (eq.symm ▸ other hkS ki)).elim
    · rw [ki, Function.update_of_ne ji, Function.update_self] at eq
      exact (allowed (eq ▸ other hjS ji)).elim
    · rw [Function.update_of_ne ji, Function.update_of_ne ki] at eq
      exact injective hjS hkS eq
  · ext a
    simp only [Finset.mem_erase, memcol]
    constructor
    · rintro ⟨different, j, hj, eq⟩
      have ji : j ≠ i := by
        rintro rfl
        exact different (by simpa only [Function.update_self] using eq.symm)
      rw [Function.update_of_ne ji] at eq
      exact ⟨fun chosen => ji (injective hj hi (eq.trans chosen)), j, hj, eq⟩
    · rintro ⟨different, j, hj, eq⟩
      have ji : j ≠ i := fun same => different (eq.symm.trans (congrArg (wireLabel ∘ v) same))
      refine ⟨fun e => allowed (eq.trans e ▸ other hj ji), j, hj, ?_⟩
      simpa only [Function.update_of_ne ji] using eq

theorem columnEq {p : P} {t : Fin 6} {S T : Finset (Rank p t)}
    {v w : Rank p t → Alphabet} (same : S = T)
    (eq : ∀ i ∈ S, v i = w i) : column S v = column T w := by
  subst T
  unfold column
  apply List.map_congr_left
  intro i hi
  rw [eq i ((Finset.mem_sort _).mp hi)]

def OrderedSlots (c : Cache) (p : P) (l : Width.Labels (width p) Alphabet) :=
  ∀ s : Slot, s.p = widen (packed p) → VariableSlot s →
    c.labels s = [] ∨ ∃ (o : Owner p) (t : Fin 6) (d : Fin 8)
      (S : Finset (Rank p t)), c.labels s = column S (l o t d)

theorem columnRanks {c : Cache} {p : P} {l : Width.Labels (width p) Alphabet}
    (slots : OrderedSlots c p l) : Extracts c p l := by
  intro s hp hv
  rcases slots s hp hv with empty | ⟨o,t,d,S,eq⟩
  · let o : Owner p := ⟨0,by rw [ownerCount]; rcases owner_cases p with e|e|e <;> omega⟩
    rw [empty]
    exact ⟨o,0,0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  · rw [eq]
    obtain ⟨index,he⟩ := columnIndex S (l o t d)
    exact ⟨o,t,d,index,fun i => (he i).2⟩

namespace Ordered
abbrev Table := ∀ p : P, Option (Snapshot p)
def live {p : P} (r : Snapshot p) (o : Owner p) (t : Fin 6) :=
  Finset.univ.filter (r.present o t)
def observe {p : P} (r : Option (Snapshot p)) (l : Width.Labels (width p) Alphabet)
    (s : Slot) : List Lab × Option Lab :=
  match r, Block.decode p s with
  | some a, some c =>
    let v := l c.owner c.sector c.step
    (column (live a c.owner c.sector) v,
      (a.pick c.owner c.sector).map fun i => wireLabel (v i))
  | _, _ => ([],none)
def lookup (R : Table) (L : Vectors) (s : Slot) : List Lab × Option Lab :=
  if h : ∃ p : P, s.p = widen (packed p) then observe (R h.choose) (L h.choose) s
  else ([],none)

theorem lookup_length_le (R : Table) (L : Vectors) (s : Slot) :
    (lookup R L s).1.length ≤ 25 := by
  unfold lookup
  split
  · unfold observe
    split <;> first | exact column_length_le _ _ | simp
  · simp

variable {p : P} {R : Table} {r a : Snapshot p}
    {s : Slot} {c : Block.Column p}

theorem lookupAt (R : Table) (L : Vectors) (pos : s.p = widen (packed p)) :
    lookup R L s = observe (R p) (L p) s := by
  have e : ∃ z : P, s.p = widen (packed z) := ⟨p,pos⟩
  have eq : e.choose = p := Physical.position_inj (e.choose_spec.symm.trans pos)
  rw [lookup,dif_pos e,eq]

theorem presentMem (L : Vectors) (yes : R p = some r) (pos : s.p = widen (packed p))
    (dec : Block.decode p s = some c) (i : Rank p c.sector)
    (h : r.present c.owner c.sector i) :
    wireLabel (L p c.owner c.sector c.step i) ∈ (lookup R L s).1 := by
  rw [lookupAt R L pos,yes]
  unfold observe
  rw [dec]
  have m : i ∈ live r c.owner c.sector := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  exact List.mem_map.mpr ⟨i,(Finset.mem_sort _).mpr m,rfl⟩

theorem chosenMem (L : Vectors) (yes : R p = some r) (cov : r.Covered)
    (pos : s.p = widen (packed p)) (dec : Block.decode p s = some c) :
    ∃ x, (lookup R L s).2 = some x ∧ x ∈ (lookup R L s).1 := by
  obtain ⟨i,eq,h⟩ := r.pickExists cov c.owner c.sector
  refine ⟨_,?_,presentMem L yes pos dec i h⟩
  simp only [lookupAt R L pos,yes,observe,dec,eq,Option.map_some]

/-- Change the chosen label of an observed column while preserving the other labels. -/
theorem lookup_update_chosen (L L' : Vectors) (yes : R p = some r) (pos : s.p = widen (packed p))
    (dec : Block.decode p s = some c) (i : Rank p c.sector) (w : Alphabet)
    (pick : r.pick c.owner c.sector = some i) (present : r.present c.owner c.sector i)
    (update : L' p c.owner c.sector c.step = Function.update (L p c.owner c.sector c.step) i w)
    (nodup : (lookup R L s).1.Nodup)
    (allowed : wireLabel w ∉ (lookup R L s).1.toFinset.erase (wireLabel (L p c.owner c.sector c.step i))) :
    (lookup R L' s).2 = some (wireLabel w) ∧ (lookup R L' s).1.Nodup ∧
      (lookup R L' s).1.toFinset.erase (wireLabel w) =
        (lookup R L s).1.toFinset.erase (wireLabel (L p c.owner c.sector c.step i)) := by
  let S := live r c.owner c.sector
  let v := L p c.owner c.sector c.step
  have inside : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, present⟩
  have old : (lookup R L s).1 = column S v := by
    simp [lookupAt R L pos, yes, observe, dec, S, v]
  have new : lookup R L' s = (column S (Function.update v i w), some (wireLabel w)) := by
    simp [lookupAt R L' pos, yes, observe, dec, pick, update, S, v]
  rw [old] at nodup allowed
  rw [new, old]
  exact ⟨rfl, column_update_excluded S v i inside w nodup allowed⟩

theorem observeEq {l m : Width.Labels (width p) Alphabet} (cov : r.Covered)
    (sets : ∀ o t, live r o t = live a o t) (picks : ∀ o t, r.pick o t = a.pick o t)
    (same : ∀ o t d i, i ∈ live r o t → l o t d i = m o t d i) (s : Slot) :
    observe (some r) l s = observe (some a) m s := by
  unfold observe
  cases Block.decode p s with
  | none => rfl
  | some x =>
    obtain ⟨o,t,d⟩ := x
    obtain ⟨i,eq,h⟩ := r.pickExists cov o t
    have mem : i ∈ live r o t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    apply Prod.ext
    · exact columnEq (sets o t) (same o t d)
    · change (r.pick o t).map (fun j => wireLabel (l o t d j)) =
        (a.pick o t).map (fun j => wireLabel (m o t d j))
      rw [← picks o t,eq]
      exact congrArg (fun z => some (wireLabel z)) (same o t d i mem)

theorem extract {b : Cache} (L : Vectors) (yes : R p = some r)
    (labels : ∀ s, b.labels s = (lookup R L s).1) : Extracts b p (L p) := by
  apply columnRanks
  intro s pos _
  rw [labels,lookupAt R L pos,yes]
  unfold observe
  cases Block.decode p s with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x.owner,x.sector,x.step,live r x.owner x.sector,rfl⟩

#print axioms lookupAt
#print axioms lookup_length_le
#print axioms presentMem
#print axioms chosenMem
#print axioms lookup_update_chosen
#print axioms observeEq
#print axioms extract
end Ordered

#print axioms columnIndex
#print axioms column_length_le
#print axioms column_update_excluded
#print axioms columnEq
#print axioms columnRanks
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
