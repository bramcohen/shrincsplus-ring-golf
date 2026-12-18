import Uniform2754ChainRepairGapPartialBand
import Alias29ContactsPairProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} (f : Fin 4 → Bool) (c : ℕ) (X : Choice → ℚ)

def single (u b : ℕ) (f : Fin 4 → Bool) (l : Role) (g : Status) (p : Option Bool)
    (c : ℕ) (X : Choice → ℚ) :=
  ∑ j : Fin (offers g u b f l).length,
    let r := (offers g u b f l).get j
    shortRaw b c g p r * X r

theorem singleOff {s : Status} (h : s.live≠true) (o : Option Bool) (r : Role) :
    single u b f r s o c X = single u b f r .pending o c X := by
  cases s with
  | centered => contradiction
  | pending => rfl
  | released a i rad mark =>
    cases r with
    | none => rfl
    | some x => rcases x with ⟨k,w⟩; rfl

theorem badStripe (s : Status) (a : Option Bool) (i : Fin 4) (o : Bool) (h : a ≠ some (side i)) :
    single u b f (some (i,o)) s a c X = 0 := by
  by_cases l : s.live=true
  · apply sum_eq_zero; intro k _;have y := k.isLt;simp [offers,l] at y
  rw [singleOff f c X l]
  apply sum_eq_zero
  intro k _
  have e := List.get_mem (offers .pending u b f (some (i,o))) k
  generalize (offers .pending u b f (some (i,o))).get k = r at *
  simp only [offers,Status.live,Bool.false_eq_true,false_or] at e
  split at e
  · contradiction
  have eq := stripeReserved i o (f i) r e
  simp [shortRaw,eq,h]

theorem uncolored (e : Labeling m H) (h : ¬colored (hue (m:=m)) p e) :
    (∏ j, single u b f (role e j) (g j) (p j) c X) = 0 := by
  unfold colored at h
  push Not at h
  obtain ⟨y,hy⟩ := h
  apply prod_eq_zero (mem_univ (e y))
  rw [roleAt]
  exact badStripe f c X _ _ _ _ hy

def stripeProduct (u b q k : ℕ) (n : Bool → ℕ) (m : Mask)
    (f : Fin 4 → Bool) (c : ℕ) (X : Choice → ℚ) :=
  single u b f none .centered none c X ^ k *
  single u b f none .pending none c X ^ (q-n false-n true-k) *
  (∏ a, single u b f none .pending (some a) c X ^ room (hue (m:=m)) n a) *
  ∏ y : ↥m × Bool, single u b f (some (y.1.val,y.2)) .pending (some (hue y)) c X

theorem validProduct (h : weight g u b p ≠ 0) (r : Restrict b g) (e : Labeling m H)
    (color : colored hue p e) : (∏ j, single u b f (role e j) (g j) (p j) c X) =
      stripeProduct u b (Fintype.card H) (atAge b g 0).card (load p) m f c X := by
  let S := atAge b g 0
  have eq (j : H) : j∈S ↔ (g j).live=true := by simp [S,atAge,(legalAge (r.1 j)).1]
  have dis : ∀ j∈S, p j=none := fun j hj => validOff h j ((eq j).mp hj)
  rw [←prod_sdiff (subset_univ (univ.image e)),prod_image e.injective.injOn,stripeProduct,
    ←absentSize]
  congr 1
  · apply freeRoom color S dis
    intro j hj
    have ne : ¬∃ y, e y=j := by simpa using (mem_sdiff.mp hj).2
    rw [role,dif_neg ne]
    split
    · rename_i hj
      rw [dis j hj]
      have l := (eq j).mp hj
      cases a : g j <;> simp [a,Status.live] at l ⊢
    rename_i hj
    rw [singleOff f c X (mt (eq j).mpr hj)]
    cases p j <;> rfl
  apply prod_congr rfl
  intro y _
  have h0 : (g (e y)).live ≠ true := by
    intro z
    have t := validOff h _ z
    rw [color y] at t
    contradiction
  rw [roleAt,color y,singleOff f c X h0]

def tallyProduct (u b q k : ℕ) (n : Bool → ℕ) (m : Mask)
    (f : Fin 4 → Bool) (c : ℕ) (X : Choice → ℚ) :=
  ((∏ a, (n a).descFactorial (demand (hue (m:=m)) a):ℕ):ℚ) *
      stripeProduct u b q k n m f c X

theorem allLabels (h : weight g u b p ≠ 0) (r : Restrict b g) (m : Mask) :
    (∑ e : Labeling m H, ∏ j, single u b f (role e j) (g j) (p j) c X) =
      tallyProduct u b (Fintype.card H) (atAge b g 0).card (load p) m f c X := by
  rw [tallyProduct,←stripeCount,←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  split
  · exact validProduct f c X h r e ‹_›
  exact uncolored f c X e ‹_›
#print axioms allLabels
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
