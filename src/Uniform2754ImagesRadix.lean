import Uniform2754ImagesSize
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def Digits : List Nat → Type
  | [] => Unit
  | r::rs => Fin r × Digits rs

def join : (rs : List Nat) → Digits rs → Nat
  | [],_ => 0
  | r::rs,x => x.1.val + r*join rs x.2

theorem fits (rs : List Nat) (x : Digits rs) : join rs x < rs.prod := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih =>
    rw [join,List.prod_cons]
    calc
      _ < r + r*join rs x.2 := Nat.add_lt_add_right x.1.isLt _
      _ = r*(join rs x.2 + 1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ r*rs.prod := Nat.mul_le_mul_left _ (ih x.2)

def split : (rs : List Nat) → Fin rs.prod → Digits rs
  | [], _ => ()
  | r::rs, n =>
    have h : n.val < r*rs.prod := n.isLt
    have p : 0 < r := Nat.pos_of_ne_zero (by intro e; subst r; rw [Nat.zero_mul] at h; omega)
    (⟨n.val%r,Nat.mod_lt _ p⟩,split rs ⟨n.val/r,(Nat.div_lt_iff_lt_mul p).mpr
      (by rw [Nat.mul_comm];exact h)⟩)

theorem inverse (rs : List Nat) (x : Digits rs) :
    split rs ⟨join rs x,fits rs x⟩ = x := by
  induction rs with
  | nil => cases x; rfl
  | cons r rs ih =>
    have p : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
    have a : join (r::rs) x % r = x.1.val := by
      rw [join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.1.isLt]
    have b : join (r::rs) x / r = join rs x.2 := by
      rw [join,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt x.1.isLt,Nat.zero_add]
    rw [split]
    exact Prod.ext (Fin.ext a) ((congrArg (split rs) (Fin.ext b)).trans (ih x.2))

theorem exactValue (rs : List Nat) (x : Fin rs.prod) : join rs (split rs x) = x.val := by
  induction rs with
  | nil => have h : x.val < 1 := x.isLt;rw [join];omega
  | cons r rs ih =>
    rw [join,split]
    simp only [ih]
    exact Nat.mod_add_div _ _
#print axioms inverse
#print axioms exactValue
end Alias29.U2754.Images.Format
