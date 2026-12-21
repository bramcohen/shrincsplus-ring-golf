import Uniform2754LateWeightedPoly
import Uniform2754LateWeightedFractionProof
import Uniform2754LateWeightedSum

/-! Soundness of the discrete quadratic check in fraction arithmetic. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

theorem F.val_invPos (a : F) (pos : 0 < a.val) : a.invPos.val = 1/a.val := by
  have hp : 0 < a.n := by
    have hn : 0 < (a.n : ℚ) := (div_pos_iff_of_pos_right a.posQ).mp pos
    exact_mod_cast hn
  have hx : 0 < a.n.toNat := by omega
  unfold F.invPos
  rw [dif_pos hx]
  simp only [F.val,Int.cast_natCast,one_div,inv_div]
  congr 1
  exact_mod_cast (show (a.n.toNat : ℤ) = a.n by omega)

namespace Poly
def val (q : Poly) : Quad := ⟨q.a.val,q.b.val,q.c.val⟩

@[simp] theorem val_const (x : F) : (const x).val = ⟨x.val,0,0⟩ := by
  simp [const,val]

@[simp] theorem val_add (q r : Poly) : (q.add r).val = q.val.add r.val := by
  simp [add,Quad.add,val]

@[simp] theorem val_scale (q : Poly) (v : F) : (q.scale v).val = q.val.scale v.val := by
  simp [scale,Quad.scale,val]

@[simp] theorem val_eval (q : Poly) (x : ℕ) : (q.eval x).val = q.val.eval x := by
  simp [eval,Quad.eval,val]

@[simp] theorem val_reserve (q : Poly) (v e : F) :
    (q.reserve v e).val = Quad.reserve v.val e.val q.val := by
  simp [reserve,Quad.reserve,val]
  ring

@[simp] theorem val_sum (l : List ℕ) (f : ℕ → Poly) :
    (sum l f).val = Quad.sum l (fun i => (f i).val) := by
  unfold sum Quad.sum
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,val_add,ih]

theorem checked (q : Poly) (n i : ℕ) (ok : q.check n i) : q.val.Check n i := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,F.le_iff,F.val_ofN,val_eval,
    F.val_plus,F.val_times,F.val_minus,beq_iff_eq,decide_eq_true_eq,
    Nat.cast_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ok
  obtain ⟨⟨a,b⟩,e⟩ := ok
  refine ⟨by simpa [Quad.eval,val] using a,b,?_⟩
  intro pos
  obtain ⟨⟨c,d⟩,f⟩ := e.resolve_left (not_le.mpr pos)
  exact ⟨c,fun ne => d.resolve_left ne,fun lt => f.resolve_left (not_le.mpr lt)⟩

end Poly

def Line.val (p : Line) : Rates := ⟨p.plain.val,p.old.val⟩

@[simp] theorem Line.val_poly (p : Line) (y : ℕ) : (p.poly y).val = p.val.line y := by
  simp [poly,Poly.val,val,Rates.line]

@[simp] theorem Line.val_cross (p q : Line) (y : ℕ) :
    (p.cross q y).val = p.val.cross q.val y := by
  simp [cross,poly,Poly.val,val,Rates.cross,Quad.product]

#print axioms Poly.checked
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
