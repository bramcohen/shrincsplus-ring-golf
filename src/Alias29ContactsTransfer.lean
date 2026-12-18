import Alias29ContactsSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {X : Type} {a w : Path} {r : Run} {s : ℕ}

def destination (w : Path) (s : ℕ) (r : Run) :=
  requirement (w.site (s+r.first)) (w.dir (s+r.first)) (r.atSlot r.first)

theorem contact (hr : Models a w s r) (h : r.toll=1) :
    Used (unitTape a) w (s+r.first) () ∧ a.site (s+r.first)=(destination w s r).1 := by
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span hr.1 d
  have e := hr.2 r.first (by omega)
  have m := Run.arriving hr.1 h
  rw [← e] at m
  refine ⟨(arrivalEq ..).mp m,?_⟩
  rw [destination,← e]
  exact congrArg Prod.fst (forced m)

variable (p : X → Path) {S T : Finset X} {M : ℚ}

theorem rootTransfer (old : Sparse p blank S s M) (sub : T ⊆ S)
    (hs : s+4 ≤ 44) (valid : r.valid) (d : r ≠ .dark) (h : r.toll=0)
    (models : ∀ x ∈ T, Models (p x) w s r) :
    Sparse p blank T (s+r.finalBit) (M * (r.atom 1).copies/16) := by
  have z : r.first = 0 := by cases r <;> simp_all [Run.first,Run.toll]
  have q := Run.span valid d
  have a := sparseStep p (fun _ => ()) {()} old sub models (by omega) (n:=0)
    (by omega) (by omega) (by simp) (fun _ _ _ _ _ => ⟨rfl,Subsingleton.elim _ _⟩)
  apply sparseMono p a (Finset.Subset.refl _)
  simpa using scale (R:=1) (F:=1) (L:=s+r.finalBit-s) (d:=s) (n:=0)
    valid d (by omega) (sparseNonneg p old) (by simp [h]) rfl

theorem backTransfer {b a i : ℕ} {wide : Bool} (mark : Bool)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Release (unitTape (p x)) w (4*a+i) () wide)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.toll=1) (models : ∀ x ∈ T, Models (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.finalBit)
      (M * (credit wide mark * incomingRate (b-a) r.first mark / 4096 : ℚ) *
        (r.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := (models x hx).1
  have d : r ≠ .dark := by rintro rfl;contradiction
  have q := Run.span valid d
  let n := 4*b+r.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.first := by unfold n;omega
  let z := destination w (4*b) r
  let F := fiber ((p x).site (4*a+i+1)).val n z.1.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(contact (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have c := ordinary _ w (release x (sub hx)) (contact (models x hx) h).1 hi
    (by omega) time mark
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

#print axioms rootTransfer
#print axioms backTransfer
end Short2755.Primary.RootGame.Alias29.Reentry
