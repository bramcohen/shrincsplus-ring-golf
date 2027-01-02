import Uniform2752InteriorBandGross
import Uniform2752InteriorBandJointPath
import Uniform2752InteriorBandStart

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000

section
def lags (guard : Bool) := Ico (if guard then 9 else 10 : ℕ) 20

theorem outside {a b : Site} {t : Slot} (owner : a.role.root = some t)
    (out : b.role.date-t.val ∉ lags (decide (b.role = .guard))) : rate a b = 0 := by
  have zero : excess a b = 0 := by
    by_contra ne
    obtain ⟨_,lo,hi⟩ := donor_window owner ne
    apply out
    simp only [lags,mem_Ico,decide_eq_true_eq]
    split at lo <;> split <;> first | contradiction | omega
  unfold rate
  dsimp only
  simp only [lags,mem_Ico,decide_eq_true_eq] at out
  cases h : a.role <;> rw [h,Role.root] at owner <;> try exact zero
  all_goals
    simp only [Option.some.injEq] at owner
    subst t
    simp only [directRate,outerRate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    split at out <;> split_ifs <;> first | rfl | omega | tauto

theorem gross_nonneg (A : Prices) (pos : ∀ i, 0 ≤ A i) (g : Bool) (n : ℕ) (z : ℤ) :
    0 ≤ gross A g n z := by
  rw [gross_eq]
  exact sum_nonneg fun p _ => mul_nonneg (pos _) (nonneg _ _ _ p)

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem transport_bound (w : Target) (I : Finset Slot) (y : ι)
    (upper : ι → ℚ) (A : ℕ → Prices) (z : ℕ → ℤ) (pos : ∀ n i, 0 ≤ A n i)
    (fit : ∀ t ∈ I.erase L.first,
      let b := L.atSite y
      let n := b.role.date - t.val
      n ∈ lags (decide (b.role = .guard)) →
      z n = column w t b ∧ ∃ p : ι → Port, Set.InjOn p (L.model.sitesOf t) ∧
        (∀ j ∈ L.model.sitesOf t, Represents w t (L.atSite j) (p j)) ∧
        (∀ j ∈ L.model.sitesOf t, 0 ≤ upper j ∧ upper j ≤ A n (slot (p j)))) :
    L.transport I upper y ≤
      ∑ n ∈ lags (decide ((L.atSite y).role = .guard)),
        gross (A n) (decide ((L.atSite y).role = .guard)) n (z n) := by
  let b := L.atSite y
  let g := decide (b.role = .guard)
  let lag := fun t : Slot => b.role.date - t.val
  let roots := (I.erase L.first).filter fun t => lag t ∈ lags g
  have active (t : Slot) (ht : t ∈ roots) : t.val < b.role.date := by
    have lo := (mem_Ico.mp (mem_filter.mp ht).2).1
    unfold lag at lo
    split at lo <;> omega
  have inj : Set.InjOn lag roots := by
    intro t ht u hu e
    have := active t ht
    have := active u hu
    unfold lag at e
    exact Fin.ext (by omega)
  unfold Layout.transport
  rw [← sum_subset (show roots ⊆ I.erase L.first from filter_subset _ _) (by
    intro t ht out
    have miss : lag t ∉ lags g := fun h => out (mem_filter.mpr ⟨ht,h⟩)
    refine sum_eq_zero fun i hi => ?_
    have own : (L.atSite i).role.root = some t := (mem_filter.mp hi).2
    rw [outside (b := b) own miss,mul_zero])]
  have sub : roots.image lag ⊆ lags g := image_subset_iff.mpr fun _ ht => (mem_filter.mp ht).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun n _ _ => gross_nonneg _ (pos n) g n (z n)))
  rw [sum_image inj]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,mem⟩ := mem_filter.mp ht
  obtain ⟨eq,p,one,sites,prices⟩ := fit t ht mem
  change z (lag t) = _ at eq
  rw [eq]
  exact gross_bound w t b L _ upper _ (pos _) p one sites prices
end

section
def early (A : ℕ → Prices) (guard : Bool) :=
  (if guard then 3 * A 9 0 + 7 * A 9 1 else 0) +
    (A 10 0 + 3 * A 10 1 + A 11 1)

def joint (A : ℕ → Prices) (guard : Bool) (z : ℕ → ℤ) :=
  (if guard then linear (A 9) 9 (z 9) else 0) +
    ∑ n ∈ Ico 10 14, linear (A n) n (z n)

theorem gross_sum (A : ℕ → Prices) (g : Bool) (z : ℕ → ℤ) :
    ∑ n ∈ lags g, gross (A n) g n (z n) = early A g + joint A g z +
      ∑ n ∈ Ico 14 20, linear (A n) n (z n) := by
  have tail : ∑ n ∈ Ico 14 20, gross (A n) g n (z n) =
      ∑ n ∈ Ico 14 20, linear (A n) n (z n) := by
    refine sum_congr rfl fun n hn => ?_
    have le := (mem_Ico.mp hn).1
    have a : n ≠ 9 := by omega
    have b : n ≠ 10 := by omega
    have c : n ≠ 11 := by omega
    simp [gross,directRate,outerRate,a,b,c]
  unfold lags
  rw [← sum_Ico_consecutive (fun n => gross (A n) g n (z n)) (show (if g then 9 else 10 : ℕ) ≤ 14 by cases g <;> decide)
    (show (14:ℕ) ≤ 20 by decide),tail]
  congr 1
  have ten : Ico (10:ℕ) 14 = {10,11,12,13} := by decide
  have nine : Ico (9:ℕ) 14 = {9,10,11,12,13} := by decide
  cases g <;> norm_num [early,joint,ten,nine,gross,directRate,outerRate] <;> ring

theorem path_bound (A : ℕ → Prices) (g : Bool) (z : ℕ → ℤ)
    (J : ℚ) (F : ℕ → ℚ) (hj : joint A g z ≤ J)
    (hf : ∀ n ∈ Ico 14 20, linear (A n) n (z n) ≤ F n) :
    ∑ n ∈ lags g, gross (A n) g n (z n) ≤
      early A g + J + ∑ n ∈ Ico 14 20, F n := by
  rw [gross_sum]
  exact add_le_add (add_le_add le_rfl hj) (sum_le_sum hf)
end

def initial (g : Bool) (z : ℤ) : Prop :=
  if g then 512 ≤ z ∧ z ≤ 2048 else 1024 ≤ z ∧ z ≤ 1536

def path (z : ℤ) (code : Fin 16) (pair : Bool) (n : ℕ) :=
  if n = 9 then (if pair then (z-384)%2049 else z)
  else Target.pathAt z code (n-10)

structure Bounds (A : ℕ → Prices) (g : Bool) (J : ℚ) (F : ℕ → ℚ) : Prop where
  short : ∀ z, initial g z → ∀ code pair, joint A g (path z code pair) ≤ J
  long : ∀ n ∈ Ico 14 20, ∀ z : ℤ, 0 ≤ z → z ≤ 2048 → linear (A n) n z ≤ F n

theorem vanishes {A : Prices} (zero : ∀ i : Fin 8, A ⟨2+i.val,by omega⟩ = 0)
    (n : ℕ) (z : ℤ) : linear A n z = 0 := by
  exact sum_eq_zero fun i _ => by rw [zero i,zero_mul]

def relative (w : Target) (b : Site) := w.relative b.role.date b.point.val

def Ready (w : Target) (j : Slot) (b : Site) (A : ℕ → Prices) : Prop :=
  w.Realizes j b ∧
  (b.role = .guard → ∃ z : ℤ, 512 ≤ z ∧ z ≤ 1537 ∧
    Geometry.same b.point.val ((w.pos b.role.date).val + z)) ∧
  ∀ n ∈ Ico 10 14, b.role.date < n ∨ b.role.date < j.val+10 →
    ∀ i : Fin 8, A n ⟨2+i.val,by omega⟩ = 0

variable {w : Target} {j : Slot} {b : Site} {A : ℕ → Prices}

theorem choose_path (h : Ready w j b A) :
    ∃ z code pair, initial (decide (b.role = .guard)) z ∧
      joint A (decide (b.role = .guard)) (relative w b) =
        joint A (decide (b.role = .guard)) (path z code pair) := by
  let g := decide (b.role = .guard)
  let s := b.role.date
  let start := w.start s b.point.val
  let z := if s < j.val+10 ∧ ¬g then (1024:ℤ) else start
  have init : initial g z := by
    by_cases guard : b.role = .guard
    · have hs : 9 ≤ s := by unfold s; rw [guard,Role.date]; decide
      simpa [initial,z,g,guard,start] using w.guard_start s b.point.val hs (h.2.1 guard)
    by_cases lt : s < j.val+10
    · norm_num [initial,z,g,guard,lt]
    simpa [initial,z,g,guard,lt,start,s] using w.normal h.1 (not_lt.mp lt) guard
  obtain ⟨code,guardPair,steps⟩ := w.joint s b.point.val
  obtain ⟨pair,eq⟩ : ∃ pair, relative w b 9 = path start code pair 9 := by
    rcases guardPair with left|right
    · exact ⟨false,left⟩
    exact ⟨true,right⟩
  refine ⟨z,code,pair,init,?_⟩
  unfold joint
  apply congrArg₂ (· + ·)
  · split
    · rename_i hg
      have e : z = start := if_neg (fun bad => bad.2 hg)
      rw [e,eq]
    rfl
  refine sum_congr rfl fun n hn => ?_
  by_cases skip : s < n ∨ s < j.val+10
  · rw [vanishes (h.2.2 n hn skip),vanishes (h.2.2 n hn skip)]
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have e : z = start := if_neg (fun bad => skip (Or.inr bad.1))
  have atN := steps (n-10) (by omega) (by omega)
  rw [show 10+(n-10) = n by omega] at atN
  rw [e,path,if_neg (by omega : n ≠ 9)]
  exact congrArg (linear (A n) n) atN

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
