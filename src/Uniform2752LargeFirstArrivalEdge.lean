import Uniform2752LargeFirstTicketWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame
open Contacts Donor

theorem step_to_target {w : Path} {s : ℕ} {y : Site} (atA : y.val = siteA w s) :
    step y (!(w.dir s)) = w.site (s+1) := by
  rw [w.follows,Fin.ext_iff]
  change (2*y.val+(!w.dir s).toNat)%2049 =
    (2*(w.site s).val+(w.dir s).toNat)%2049
  rw [atA,siteA,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
  have eq : 2*((w.site s).val+1024+(w.dir s).toNat)+(!w.dir s).toNat =
      2*(w.site s).val+(w.dir s).toNat+2049 := by cases w.dir s <;> simp <;> omega
  rw [eq,Nat.add_mod_right]

theorem arrival_label {w : Path} {s : ℕ} {y : Site} (atA : y.val = siteA w s) :
    y ≠ w.site s ∧ ∀ b, step y b = w.site (s+1) ↔ b = !(w.dir s) := by
  have inj (v : Site) (a b : Bool) (h : step v a = step v b) : a = b := by
    cases a <;> cases b
    · rfl
    · exact (distinct v h).elim
    · exact (distinct v h.symm).elim
    · rfl
  have stepA := step_to_target atA
  constructor
  · intro e
    rw [e,w.follows] at stepA
    have := inj _ _ _ stepA
    cases h : w.dir s <;> simp [h] at this
  intro b
  exact ⟨fun h => inj _ _ _ (h.trans stepA.symm),fun e => e.symm ▸ stepA⟩

end BoundaryFrame
namespace BoundaryFrame
open Contacts Donor Contacts.Sieve.Large Contacts.Sieve.Small

def enters {q : ℕ} (p : Tapes (Fin q)) (w : Path) (l : Fin q) (s : ℕ) :=
  decide (p.dir l s = !(w.dir s))

theorem route_arrival {xs : List Arc} {ys : List Marker} {j q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, inside a) (r : Pick xs ys)
    (mark : (frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    {s : ℕ} (date : s = j+1+age xs ys r)
    (atA : (p.pos l s).val = siteA w s) :
    s = j+nearTag xs ∧ p.pos l s ≠ w.site s ∧
      selectedChange w j xs (enters p w l s) =
        if p.pos l (s+1) = w.site (s+1) then .forced s else .normal := by
  have hi : age xs ys r ≤ 8 := by cases r <;> simp only [age] <;> omega
  have pow : 2^(age xs ys r) ≤ 256 := Nat.pow_le_pow_right (by decide) hi
  obtain ⟨lo,up,atY⟩ := mark
  unfold Geometry.size at up
  have hx : (coordX xs ys r).toNat ≤ 2^(age xs ys r) := by
    exact_mod_cast (show ((coordX xs ys r).toNat : ℤ) ≤ 2^(age xs ys r) by omega)
  rw [← Int.toNat_of_nonneg lo] at atY
  obtain ⟨eq,run⟩ := arrival (by omega) hx atY (date ▸ atA)
  have tag := tag_of_hit e pos r eq
  obtain ⟨ne,dir⟩ := arrival_label atA
  have enter : enters p w l s = true ↔ p.pos l (s+1) = w.site (s+1) := by
    rw [p.follows,dir,enters,decide_eq_true_eq]
  refine ⟨by omega,ne,?_⟩
  rw [selectedChange,tag,if_neg (Nat.succ_ne_zero _),exit_case run,
    show j+(age xs ys r+1) = s by omega,if_congr enter rfl rfl]

end BoundaryFrame
namespace BoundaryFrame
open Contacts Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

theorem edge_lands {w : Path} {j i : ℕ} {y : Site}
    (mark : (frame w j).atSite i y (1024+((2^i : ℕ) : ℤ))) :
    lands w (j+1) i (edge w j i) y := by
  unfold lands
  have a := step_mul (w.site j) (!(w.dir j)) (2^i)
  have b := step_mul (w.site j) (w.dir j) (2^i)
  rw [w.follows]
  have e : size i * ((Sibling w j).val : ℤ) = (((Sibling w j).val * 2^i : ℕ) : ℤ) := by
    unfold size
    push_cast
    ring
  have pow : size i = ((2^i : ℕ) : ℤ) := by simp [size]
  unfold frame FrameOf.atSite at mark
  simp only [Geometry.same,orient] at mark
  rw [e] at mark
  simp only [pow] at mark
  unfold Sibling at mark
  cases h : w.dir j <;>
    simp only [h,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false,zero_mul,one_mul] at mark a b <;>
    simp only [edge,h,Bool.false_eq_true,if_true,if_false] <;> omega

theorem later_edge {w : Path} {j t h : ℕ} {y : Site}
    (arr : lands w t (h+1) (edge w j (h+1)) y) (zero : w.dir t = !(w.dir j)) :
    lands w (t+1) h (edge w j h) y := by
  have eq : edge w j (h+1) = (w.dir t).toNat * 2^h + edge w j h := by
    rw [zero]
    cases a : w.dir j <;> simp [edge,a,pow_succ] <;> omega
  unfold lands at *
  rw [arr,eq,w.follows,add_assoc _ 1024 (edge w j h),Nat.add_mod ((step _ _).val * _),
    step_mul,← Nat.add_mod,pow_succ]
  apply congrArg (· % 2049)
  ring

theorem near_arrival {w : Path} {j i : ℕ} {y : Site}
    (mark : (frame w j).atSite i y (1024+((2^i : ℕ) : ℤ)))
    (run : initialZeros w j (i+1)) : y.val = siteA w (j+1+i) := by
  have move (n h : ℕ) (age : i = n+h) : lands w (j+1+n) h (edge w j h) y := by
    induction n generalizing h with
    | zero =>
      simp only [Nat.zero_add] at age
      subst h
      exact edge_lands mark
    | succ n ih => exact later_edge (ih (h+1) (by omega)) (run n (by omega))
  have arr := move i 0 rfl
  unfold lands at arr
  rw [Nat.mod_eq_of_lt y.isLt] at arr
  rw [arr,siteA,run i (by omega)]
  cases b : w.dir j <;> simp [edge,b]

end BoundaryFrame
namespace BoundaryFrame
open Contacts Donor

theorem at_arrival_iff {w : Path} {j i : ℕ} {y : Site}
    (hi : i ≤ 8) (mark : (frame w j).atSite i y (1024+((2^i : ℕ) : ℤ))) :
    y.val = siteA w (j+1+i) ↔ initialZeros w j (i+1) := by
  have pow : 2^i ≤ 256 := Nat.pow_le_pow_right (by decide) hi
  exact ⟨fun eq => (arrival (by omega) le_rfl mark eq).2,near_arrival mark⟩

theorem terminal_change {w : Path} {j i : ℕ} {y : Site}
    (hi : i ≤ 8) (mark : (frame w j).atSite i y (1024+((2^i : ℕ) : ℤ)))
    (exit : Bool) :
    let c := scan (withExit w j (i+1) exit) (i+1) j
    (y.val = siteA w (j+1+i) ∧
      c = if exit then .forced (j+(i+1)) else .normal) ∨
    (y.val ≠ siteA w (j+1+i) ∧ ∃ s, j < s ∧ s ≤ j+1+i ∧ c = .free s) := by
  intro c
  by_cases h : y.val = siteA w (j+1+i)
  · exact Or.inl ⟨h,exit_case ((at_arrival_iff hi mark).mp h) exit⟩
  refine Or.inr ⟨h,?_⟩
  have miss := mt (at_arrival_iff hi mark).mpr h
  unfold initialZeros at miss
  push Not at miss
  let n := Nat.find miss
  have spec : n < i+1 ∧ w.dir (j+1+n) ≠ !(w.dir j) := Nat.find_spec miss
  have run : initialZeros w j n := by
    intro a ha
    by_contra bad
    exact Nat.find_min miss ha ⟨by omega,bad⟩
  have eq : w.dir (j+1+n) = w.dir j := by
    cases a : w.dir (j+1+n) <;> cases b : w.dir j <;> simp [a,b] at spec ⊢
  refine ⟨j+1+n,by omega,by omega,free_case exit _ ?_⟩
  rw [show i+1 = n+(i-n+1) by omega,skip_run run,scan_next,show j+n+1 = j+1+n by omega]
  simp [bit,eq]

end BoundaryFrame
#print axioms BoundaryFrame.route_arrival
#print axioms BoundaryFrame.near_arrival
#print axioms BoundaryFrame.terminal_change
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
