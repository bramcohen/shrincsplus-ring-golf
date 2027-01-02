import Uniform2752LargeSweepFresh
import Alias29ExternalEvent

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 450000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset Contacts
noncomputable section

section
variable {Y K : Type} {p : Y → Path} {μ : Y → ℚ} {key : Y → K}
    {S : Finset Y} {N D t : ℕ} {M : ℚ}

/-- Forget a terminal segment of a tape without changing the carrier or
the weights. Grouping by the discarded bits pays exactly their factor. -/
theorem tape_drop (old : TapeCap p μ key S N t M) (td : t ≤ D) (dn : D ≤ N) :
    TapeCap p μ key S D t M := by
  intro V sub same
  have h := tape_group old sub (fun x => read (p x) D (N-D)) univ
    (fun _ _ => mem_univ _) (by
      intro x hx y hy e
      refine ⟨(same x hx y hy).1,fun i hi lt => ?_⟩
      by_cases low : i < D
      · exact (same x hx y hy).2 i hi low
      have bit := congrFun e (⟨i-D,by omega⟩ : Fin (N-D))
      change (p x).dir (D+(i-D)) = (p y).dir (D+(i-D)) at bit
      simpa only [show D+(i-D)=i by omega] using bit)
  rw [card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ M,
    show N-t = D-t+(N-D) by omega,pow_add,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem tape_initial_drop (key : Y → K) (dn : D ≤ N) (hM : 0 ≤ M)
    (bound : ∀ x ∈ S, μ x * 2^N ≤ M)
    (unique : ∀ x ∈ S, ∀ y ∈ S, key x = key y →
      (∀ i, i < N → (p x).dir i = (p y).dir i) → x = y) :
    TapeCap p μ key S D 0 M :=
  tape_drop (tape_initial key hM bound unique) (Nat.zero_le _) dn

end

abbrev Tape45 (width : ℕ) := Fin width × Bits 45

def walk45 {width : ℕ} (hw : width ≤ 2049) (x : Tape45 width) : Path :=
  let o : Site := ⟨x.1.val,lt_of_lt_of_le x.1.isLt hw⟩
  let d := fun j => if h : j < 45 then x.2 ⟨j,h⟩ else false
  let s := Nat.rec (motive := fun _ => Site) o (fun j y => step y (d j))
  ⟨s,d,fun _ => rfl⟩

theorem walk45_dir {width : ℕ} (hw : width ≤ 2049) (x : Tape45 width) (i : Fin 45) :
    (walk45 hw x).dir i.val = x.2 i := by
  simp only [walk45,dif_pos i.isLt]

theorem initial45 {width D : ℕ} (hw : width ≤ 2049) (hd : D ≤ 45)
    (S : Finset (Tape45 width)) (M : ℚ) (hM : 0 ≤ M) :
    TapeCap (walk45 hw) (fun _ => M/2^45) Prod.fst S D 0 M := by
  refine tape_initial_drop Prod.fst hd hM (fun _ _ => ?_) ?_
  · exact le_of_eq (div_mul_cancel₀ M (by positivity))
  · intro x _ y _ same eq
    refine Prod.ext same (funext fun i => ?_)
    rw [← walk45_dir hw x i,← walk45_dir hw y i]
    exact eq i.val i.isLt

open _root_.Alias29.Digest (Ticket)

def tape45 (k : Fin 3) (x : Ticket) : Tape45 (Event.width k) :=
  (Event.owner k x, fun i => Event.turn x i.val)

theorem width45 (k : Fin 3) : Event.width k ≤ 2049 :=
  (Event.limits k).2.trans (by decide)

theorem physical45 (k : Fin 3) (x : Ticket) (s : ℕ) (hs : s ≤ 45) :
    (walk45 (width45 k) (tape45 k x)).site s = (Event.path k x).site s := by
  induction s with
  | zero => rfl
  | succ i ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    have h : (walk45 (width45 k) (tape45 k x)).dir i = (Event.path k x).dir i :=
      walk45_dir _ _ ⟨i,hs⟩
    rw [h]

/-- The off-center label measure stays uniform on 45-bit tapes even
when the terminal guard ends the charged history at date 44. -/
theorem first_witness45 {width D n u omitSite dst : ℕ} {c : ℚ}
    (hw : width ≤ 2049) (hd : D ≤ 45)
    (T : Finset (Tape45 width)) (hx : omitSite < width) (hy : dst < 2049)
    (nu : n ≤ u) (ud : u ≤ D)
    (off : ∀ x ∈ T, x.1.val ≠ omitSite)
    (arrive : ∀ x ∈ T, ((walk45 hw x).site n).val = dst)
    (fixed : ∀ x ∈ T, ∀ y ∈ T, ∀ i, n ≤ i → i < u →
      (walk45 hw x).dir i = (walk45 hw y).dir i)
    (hs : List Hop) (rest : followsTape (walk45 hw) T D u hs)
    (price : labelBudget width n / 2^(u-n) * (hs.map Hop.price).prod ≤ c) :
    witnessed (walk45 hw) (fun _ => (1 / ((width-1 : ℕ) : ℚ)) / 2^45) T D c :=
  first_witness Prod.fst hx hy
    (initial45 hw hd T (1 / ((width-1 : ℕ) : ℚ)) (by positivity))
    (Subset.refl T) nu ud (fun _ _ => rfl) off arrive fixed hs rest price

#print axioms tape_initial_drop
#print axioms initial45
#print axioms physical45
#print axioms first_witness45
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
