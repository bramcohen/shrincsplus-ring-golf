import Uniform2752ReaderRiskCount

/-! Trace equal inputs back through a unary chain or the square-prefix
pairing at the top half step. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Width
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def coord (i : ℕ) (right : Bool) : ℕ :=
  let r := Nat.sqrt i
  let j := i - r*r
  if j < r then (if right then j else r) else (if right then r else j-r)

def unpack (x y : ℕ) := if y < x then x*x+y else y*y+y+x

theorem inverse (i : Fin 25) : unpack (coord i.val false) (coord i.val true) = i.val := by
  revert i
  decide +kernel

def child (s : Fin 6) (h : s.val < 2) (b : Bool) : Fin 6 :=
  ⟨2 + 2*s.val + b.toNat, by cases b <;> simp <;> omega⟩

theorem fits (w : Width) (s : Fin 6) (h : s.val < 2)
    (i : Fin (w.length s)) (b : Bool) :
    coord i.val b < w.length (child s h b) := by
  revert b i h s
  cases w <;> decide +kernel

variable {w : Width} {Y : Type}

abbrev Labels (w : Width) (Y : Type) :=
  Fin w.owners → (s : Fin 6) → Fin 8 → Fin (w.length s) → Y

def matchesAt (v : Labels w Y) (t : w.Test) (d : Fin 8) : Prop :=
  v t.1 t.2.1.1 d ⟨t.2.1.2.2.val, lt_trans t.2.1.2.2.isLt t.2.1.2.1.isLt⟩ =
  v t.1 t.2.1.1 d t.2.1.2.1

def equal (v : Labels w Y) (t : w.Test) : Prop := matchesAt v t t.2.2

def tip (v : Labels w Y) (p : Fin w.owners) (s : Fin 6) (h : s.val < 2)
    (i : Fin (w.length s)) (b : Bool) : Y :=
  v p (child s h b) 7 ⟨coord i.val b, fits w s h i b⟩

def same (v : Labels w Y) (t : w.Test) : Prop :=
  if hd : 0 < t.2.2.val then matchesAt v t ⟨t.2.2.val - 1, by omega⟩
  else ∃ h : t.2.1.1.val < 2, ∀ b,
    tip v t.1 t.2.1.1 h ⟨t.2.1.2.2.val, lt_trans t.2.1.2.2.isLt t.2.1.2.1.isLt⟩ b =
    tip v t.1 t.2.1.1 h t.2.1.2.1 b

theorem prior (v : Labels w Y) (t : w.Test) (hit : same v t) :
    ∃ u, stage u < stage t ∧ equal v u := by
  unfold same at hit
  split at hit
  · rename_i hd
    let d : Fin 8 := ⟨t.2.2.val - 1, by omega⟩
    refine ⟨(t.1,t.2.1,d), ?_, hit⟩
    change _ + d.val < _ + t.2.2.val
    exact Nat.add_lt_add_left (by dsimp [d]; omega) _
  obtain ⟨h,eq⟩ := hit
  let s := t.2.1.1
  let j := t.2.1.2.1
  let i : Fin (w.length s) := ⟨t.2.1.2.2.val, lt_trans t.2.1.2.2.isLt j.isLt⟩
  have ij : i.val < j.val := t.2.1.2.2.isLt
  have cap : w.length s ≤ 25 := by
    have all (a : Width) (r : Fin 6) : a.length r ≤ 25 := by
      revert r
      cases a <;> decide +kernel
    exact all _ _
  have diff : ∃ b, coord i.val b ≠ coord j.val b := by
    by_contra! hn
    have a := inverse ⟨i.val, lt_of_lt_of_le i.isLt cap⟩
    have c := inverse ⟨j.val, lt_of_lt_of_le j.isLt cap⟩
    dsimp only at a c
    rw [hn false, hn true, c] at a
    exact (ne_of_lt ij) a.symm
  obtain ⟨b,ne⟩ := diff
  let q := child s h b
  have hq : 2 ≤ q.val := by dsimp [q,child]; omega
  have aux (x y : Fin (w.length s)) (lt : coord x.val b < coord y.val b)
      (e : tip v t.1 s h x b = tip v t.1 s h y b) :
      ∃ u, stage u < stage t ∧ equal v u := by
    let u : w.Test := (t.1,⟨q,⟨⟨coord y.val b, fits w s h y b⟩,⟨coord x.val b,lt⟩⟩⟩,7)
    exact ⟨u,quarter_first u t hq h,e⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact aux i j lt (eq b)
  · exact aux j i gt (eq b).symm

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk.Width
