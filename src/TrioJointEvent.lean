import TrioSuffix
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

structure Event where
  paths : Finset Wire
  price : ℚ
  valid : (paths.card:ℚ) ≤ (16*2^44)*price

def ordinary (p : Pattern) : Event := ⟨allowed p,mass p,countBound p⟩
theorem physical {p : Pattern} {v : Path} (h : realizes v p) :
    wire v ∈ (ordinary p).paths := mem_filter.mpr ⟨mem_univ _,toWire h⟩

def finalBit (p : Pattern) (L s y b : ℕ) (hl : p.rest = 2*L) : Event where
  paths := projected p s y b
  price := mass p * ((area (s*L) L y).card / (2*(L:ℚ)))
  valid := by
    have h := projectedCount p L s y b hl
    rw [hl] at h
    have u := Nat.cast_le (α:=ℚ) |>.mpr h
    push_cast at u
    have a : 0 < L := by have := p.pos; omega
    rw [←mul_div_assoc,←mul_div_assoc,←mul_assoc]
    apply (le_div_iff₀ (by positivity : (0:ℚ) < 2*L)).mpr
    exact u.trans (mul_le_mul_of_nonneg_right (countBound p) (by positivity))

def unmarked (y b : ℕ) : Event where
  paths := univ.filter fun x => aligned y (x.val/2%2049) ∧ x.val%2=b
  price := 15/16 * ((area 0 (16*2^43) y).card / (30*2^43:ℚ))
  valid := by
    have h : (univ.filter fun x : Wire => aligned y (x.val/2%2049) ∧ x.val%2=b).card ≤
        (area 0 (16*2^43) y).card := by
      apply card_le_card_of_injOn (fun x : Wire => x.val/2)
      · intro x hx
        have u := x.isLt
        exact mem_filter.mpr ⟨mem_range.mpr (by change x.val/2<16*2^43; omega),
          by rw [zero_add]; exact (mem_filter.mp hx).2.1⟩
      · intro x hx z hz eq
        have a : x.val%2=b := (mem_filter.mp hx).2.2
        change x.val/2 = z.val/2 at eq
        have c : z.val%2=b := (mem_filter.mp hz).2.2
        exact Fin.ext (by omega)
    apply (Nat.cast_le.mpr h).trans
    exact le_of_eq (by ring)

def ind (e : Event) (v : Path) : ℚ := if wire v ∈ e.paths then 1 else 0
theorem indNN (e : Event) (v : Path) : 0 ≤ ind e v := by unfold ind; split <;> norm_num
theorem single (e : Event) : umean Path (ind e) ≤ e.price := by
  unfold ind
  rw [aliasLaw (fun x => if x ∈ e.paths then 1 else 0),umean,Fintype.card_fin]
  simp only [sum_boole,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,filter_mem_eq_inter,univ_inter]
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<16*2^44)).mpr
  rw [mul_comm e.price]
  exact e.valid

theorem eventContact {i : Fin 31} {a b : ℕ} {W : Type} [Fintype W]
    (ev : Phys → W → Fin (load i) → Event) (cost : Phys → W → ℚ)
    (nn : ∀ x w, 0 ≤ cost x w)
    (cover : ∀ x B, 0 < dp i B x → ∃ w, dp i B x ≤ cost x w ∧
      ∀ j, wire (B j) ∈ (ev x w j).paths)
    (cap : ∀ x, (∑ w, cost x w * ∏ j, (ev x w j).price) ≤
      envelope (scaledOut a) (scaledOut b) x) : transfer i a b := by
  apply (remaining i).mpr
  intro x
  let f (w : W) (B : Fin (load i) → Path) := ∏ j, ind (ev x w j) (B j)
  have h (B : Fin (load i) → Path) : dp i B x ≤ ∑ w, cost x w * f w B := by
    have pos (w : W) (_ : w ∈ univ) : 0 ≤ cost x w * f w B :=
      mul_nonneg (nn _ _) (prod_nonneg fun _ _ => indNN _ _)
    by_cases hp : 0 < dp i B x
    · obtain ⟨w,price,marks⟩ := cover x B hp
      apply le_trans _ (single_le_sum pos (mem_univ w))
      have e : f w B = 1 := prod_eq_one fun j _ => if_pos (marks j)
      rw [e,mul_one]
      exact price
    · exact (le_of_not_gt hp).trans (sum_nonneg pos)
  apply (umean_mono h).trans
  rw [umean_sum]
  apply le_trans _ (cap x)
  apply sum_le_sum
  intro w _
  rw [umean_mul_left]
  apply mul_le_mul_of_nonneg_left _ (nn _ _)
  unfold f
  rw [Rank.product (fun j v => ind (ev x w j) v)]
  exact prod_le_prod (fun _ _ => umean_nonneg (indNN _)) (fun _ _ => single _)
#print axioms finalBit
#print axioms unmarked
#print axioms eventContact
end
end Short2755.Primary.Trio.Joint
