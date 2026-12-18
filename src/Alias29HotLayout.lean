import Alias29Layout
namespace Alias29.Digest
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
def flatIndex (q v raw : Nat) :=
  q/108098%29*10782720 + (128*(v%5265%39)+79872*(v%5265/39)) + raw/2^18%128 + raw/2^25%16*4992

def carry (a : Answer) : Nat :=
  (limbs a).2.1.val/base * 33546 + (limbs a).2.2.2.val/p

theorem limbV (a : Answer) : (limbs a).2.1.val = a.val / 2^78 % 2^50 := by
  change a.val / 2^64 / 2^14 % 2^50 = _
  rw [Nat.div_div_eq_div_mul];rfl

theorem limbW (a : Answer) : (limbs a).2.2.1.val = a.val / 2^130 % 2^62 := by
  change a.val / 2^64 / 2^14 / 2^50 / 4 % 2^62 = _
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul];rfl

theorem limbZ (a : Answer) : (limbs a).2.2.2.val = a.val / 2^193 := by
  change a.val / 2^64 / 2^14 / 2^50 / 4 / 2^62 / 2 = _
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul];rfl

theorem rawBits_low (a : Answer) : (limbs a).1.val%2^64 = a.val%2^64 := by
  let b := chunks a
  let h := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
  change (a.val%2^64 + 2^64*h)%2^64 = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

def taken (x : Accepted) : Input :=
  let u := fields (accepted x)
  joined (permute u).2.2.1

theorem slice (r a b m : Nat) (h : a*b ∣ m) : r%m/a%b = r/a%b := by
  rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

theorem packNat (r v q : Nat) :
    q/108098%29*10782720 +
      (r/512/512/128%16 + 16*(v%base/39%135))*4992 +
      (r/512/512%128 + 128*(v%base%39)) =
      flatIndex q v (r%2^64) := by
  unfold flatIndex
  have p1 : v%base/39%135 = v%5265/39 := by
    rw [slice v 39 135 base (by decide)]
    exact (Nat.mod_mul_right_div_self v 39 135).symm
  rw [slice r (2^18) 128 (2^64) (by decide),slice r (2^25) 16 (2^64) (by decide),
      Nat.mod_mod_of_dvd v (by decide : 39 ∣ base),Nat.mod_mod_of_dvd v (by decide : 39 ∣ 5265), p1,
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  change q/108098%29*10782720 +
      (r/2^25%16 + 16*(v%5265/39))*4992 +
      (r/2^18%128 + 128*(v%39)) = _
  ring

theorem flatIndex_layout (x : Accepted) :
    (flatten (taken x)).1.val =
      flatIndex (carry x.val) (limbs x.val).2.1.val (x.val.val%2^64) := by
  refine Eq.trans ?_ (congrArg (flatIndex (carry x.val) (limbs x.val).2.1.val) (rawBits_low x.val))
  exact packNat (limbs x.val).1.val (limbs x.val).2.1.val (carry x.val)

theorem slot_layout (x : Accepted) :
    (layout x).1.2.2.1.val = x.val.val%2^64/512%512 :=
  (slice (limbs x.val).1.val 512 512 (2^64) (by decide)).symm.trans
    (congrArg (fun n => n/512%512) (rawBits_low x.val))

theorem mark_layout (x : Accepted) :
    (layout x).2.2.2.2.1.val = carry x.val%108098 := rfl
set_option maxHeartbeats 16000
set_option maxRecDepth 512
theorem row_order (u : X × X × Output × Aux) :
    (order u).1.2.2.2 = u.2.2.1.1.2 := by
  rcases u with ⟨x,y,⟨⟨a,b⟩,z⟩,q⟩
  rfl
theorem mapped_output (u : Repacked) : (mapped u).2.2.1 = positionEquiv (joined u.2.2.1) := rfl
theorem row_expand (c : Cells) : (expand c).1.2.val = (point c.1.val).2.1 := rfl
theorem map_expand (i : Input) : positionEquiv i = expand (flatten i) := rfl
theorem layout_order (x : Accepted) :
    layout x = order (mapped (permute (fields (accepted x)))) := rfl

theorem row_layout (x : Accepted) :
    (layout x).1.2.2.2.val =
      (point (flatIndex (carry x.val) (limbs x.val).2.1.val (x.val.val%2^64))).2.1 := by
  let u := permute (fields (accepted x))
  have a := congrArg (fun j : Physical => j.1.2.2.2.val) (layout_order x)
  have b := congrArg Fin.val (row_order (mapped u))
  have c := congrArg (fun j : Output => j.1.2.val) (mapped_output u)
  have d := congrArg (fun j : Output => j.1.2.val) (map_expand (joined u.2.2.1))
  have e := row_expand (flatten (joined u.2.2.1))
  have f := congrArg (fun j => (point j).2.1) (flatIndex_layout x)
  exact a.trans (b.trans (c.trans (d.trans (e.trans f))))
#print axioms row_layout
end Alias29.Digest
