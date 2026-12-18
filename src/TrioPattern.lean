import TrioEncode
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

structure Pattern where
  start : Fin 16
  same : Bool
  marks : List Mark
  rest : ℕ
  pos : 0 < rest
  width : size rest marks = 2^44

def possible (p : Pattern) (x : Wire) : Prop :=
  (if p.same then x.val/2^44 = p.start.val else x.val/2^44 ≠ p.start.val) ∧
  marked p.rest x.val p.marks
def allowed (p : Pattern) := univ.filter (possible p)
def mass (p : Pattern) : ℚ :=
  if p.same then volume p.marks/16
  else match p.marks with
       | [] => 15/16
       | t::ts => (15/16)*(t.firstRate * volume ts)

theorem sameCount (p : Pattern) (hp : p.same=true) :
    (allowed p).card ≤ (runs p.rest p.start p.marks).card := by
  have ok (x : Wire) (h : x ∈ allowed p) :
      x.val/2^44 = p.start.val ∧ marked p.rest x.val p.marks := by
    simpa only [allowed,mem_filter,mem_univ,true_and,possible,hp,if_true] using h
  apply card_le_card_of_injOn (fun x : Wire => x.val % 2^44)
  · intro x hx
    obtain ⟨e,m⟩ := ok x hx
    have a := readBack p.pos _ m
    rw [p.width,e,Nat.mod_eq_of_lt (show p.start.val < 2049 by omega)] at a
    exact a
  · intro x hx y hy h
    have a := (ok x hx).1
    have b := (ok y hy).1
    change x.val%2^44=y.val%2^44 at h
    exact Fin.ext (by omega)

theorem quiet (p : Pattern) (hp : p.same=false) : (allowed p).card ≤ 15*2^44 := by
  let S := (range 16).erase p.start.val
  have k : S.card = 15 := by
    unfold S
    rw [card_erase_of_mem (mem_range.mpr p.start.isLt),card_range]
  have h : (allowed p).card ≤ (S ×ˢ range (2^44)).card := by
    apply card_le_card_of_injOn (fun x : Wire => (x.val/2^44,x.val%2^44))
    · intro x hx
      have u := (mem_filter.mp hx).2.1
      simp only [hp,Bool.false_eq_true,if_false] at u
      have v := x.isLt
      apply mem_product.mpr
      exact ⟨mem_erase.mpr ⟨u,mem_range.mpr (by change x.val/2^44<16; omega)⟩,
        mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
    · intro x hx y hy e
      have h : x.val/2^44=y.val/2^44 ∧ x.val%2^44=y.val%2^44 := Prod.mk.inj e
      exact Fin.ext (by omega)
  rw [card_product,k,card_range] at h
  exact h

theorem countBound (p : Pattern) : ((allowed p).card:ℚ) ≤ (16*2^44)*mass p := by
  unfold mass
  cases hp : p.same with
  | true =>
    rw [if_pos rfl]
    have h := joint p.rest p.start p.marks
    rw [p.width,Nat.cast_pow,Nat.cast_ofNat] at h
    apply ((Nat.cast_le.mpr (sameCount p hp)).trans h).trans
    exact le_of_eq (by ring)
  | false =>
    rw [if_neg (by decide)]
    cases he : p.marks with
    | nil =>
      apply (Nat.cast_le.mpr (quiet p hp)).trans
      norm_num
    | cons t ts =>
      have wd : size p.rest (t::ts) = 2^44 := he ▸ p.width
      have h : (allowed p).card ≤ (firstRuns p.rest p.start t ts).card := by
        apply card_le_card_of_injOn (fun x : Wire => x.val)
        · intro x hx
          have m := (mem_filter.mp hx).2
          simp only [possible,hp,Bool.false_eq_true,if_false,he] at m
          exact enterOther p.pos p.start t ts (by rw [wd]; exact x.isLt)
            (by rw [wd]; exact m.1) m.2
        · exact Fin.val_injective.injOn
      have a := jointStart p.rest p.start t ts
      rw [wd,Nat.cast_pow,Nat.cast_ofNat] at a
      apply ((Nat.cast_le.mpr h).trans a).trans
      exact le_of_eq (by ring)

def hit (p : Pattern) (v : Path) : ℚ := if possible p (wire v) then 1 else 0
theorem one (p : Pattern) : umean Path (hit p) ≤ mass p := by
  change umean Path (fun v => if possible p (wire v) then 1 else 0) ≤ _
  rw [aliasLaw (fun x => if possible p x then 1 else 0),umean,Fintype.card_fin]
  simp only [sum_boole,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<16*2^44)).mpr
  rw [mul_comm (mass p)]
  exact countBound p
#print axioms one
end
end Short2755.Primary.Trio.Joint
