import SiblingGrid
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable (i : Fin 31) (x : Phys) (B : Helpers i)
def share (s : Index) (w : Column i) :=
  umean Word (fun a => if forced i B (fun _ => w) x s a then (1:ℚ) else 0)
theorem joinedProduct (R : Matrix (load i)) :
    joined i B R x = Trio.base i * ∏ s, share i x B s (R s) := rfl
theorem small (s : Index) (w : Column i) (h : share i x B s w ≠ 0) :
    1/255 ≤ share i x B s w := by
  unfold share umean at *
  simp only [Word,Fintype.card_fin,Nat.cast_ofNat] at h ⊢
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have e : ∃ a, forced i B (fun _ => w) x s a := by
    by_contra! t
    simp [t] at h
  obtain ⟨a,ha⟩ := e
  apply le_trans _ (single_le_sum (f:=fun a : Word =>
    if forced i B (fun _ => w) x s a then (1:ℚ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ a))
  rw [if_pos ha]

def select (s : Index) (w : Column i) := Block.locate (share i x B s w)
def knot (s : Index) (w : Column i) (h : share i x B s w ≠ 0) :=
  bracket (small i x B s w h) (show share i x B s w ≤ 1 from umean_le_one_of_ind _)
theorem chooseKnot (s : Index) (w : Column i) (h : share i x B s w ≠ 0) :
    select i x B s w = some (knot i x B s w h) := by
  rw [select,Block.locate,dif_pos ⟨small i x B s w h,umean_le_one_of_ind _⟩]
  rfl
def last := terminal (Trio.base i) (contacts i x B).card
variable (R : Matrix (load i))
theorem evaluated (h : ∀ s, share i x B s (R s) ≠ 0) (l : List Index) :
    fixed (select i x B) (last i x B) R l =
      run (last i x B) (l.map fun s => knot i x B s (R s) (h s)) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [fixed,chooseKnot i x B _ _ (h s),ih,List.map_cons,run]

theorem dead (s : Index) (h : share i x B s (R s) = 0)
    (l : List Index) (hs : s ∈ l) (j : ℕ) :
    fixed (select i x B) (last i x B) R l j = 0 := by
  induction l generalizing j with
  | nil => simp at hs
  | cons t l ih =>
    rw [fixed]
    rcases List.mem_cons.mp hs with e|e
    · subst t
      have eq : select i x B s (R s) = none := by
        rw [select,Block.locate,h,dif_neg (by norm_num)]
      rw [eq]; rfl
    · cases select i x B t (R t) <;> simp only [action,ih e,mul_zero,add_zero]

theorem physical (hi : load i ≤ 18) :
    fullScore i FullGuard.keep x B R ≤ fixed (select i x B) (last i x B) R slots 0 := by
  by_cases h : ∀ s, share i x B s (R s) ≠ 0
  · rw [evaluated i x B R h]
    apply coveredCoin i hi x B R (Trio.base i) (slots.map fun s => knot i x B s (R s) (h s))
      (contacts i x B).card _ (div_nonneg (ActiveCert.positive i) (by positivity)) _ le_rfl (fun n hn => runCover _ _ n _ hn)
    rw [joinedProduct]
    simp only [List.map_map,Function.comp_def,knot,bracketVal]
    rw [←List.prod_toFinset _ ordered.1,ordered.2]
  · push Not at h
    obtain ⟨s,t⟩ := h
    rw [dead i x B R s t _ (by rw [←List.mem_toFinset,ordered.2]; exact mem_univ _) 0]
    apply coveredCoin i hi x B R 0 [] (contacts i x B).card _ le_rfl _ le_rfl
    · intro n _
      simp [coin,highPair,highSide]
    · rw [joinedProduct,prod_eq_zero (mem_univ s) t,mul_zero,zero_mul]
#print axioms physical
end
end Short2755.Primary.Trio.Track.Sibling
