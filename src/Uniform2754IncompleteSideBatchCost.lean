import Uniform2754IncompleteSideBatch
namespace Uniform2754.SideEval.Wide.Batch
set_option maxHeartbeats 2200000
variable {b : Batch} {e v : ℕ}

theorem productAt (g : b.Grid) (ok : b.fits e v = true) (j x : ℕ) (hj : j ≤ 10) :
    b.weighted v j = vec b.w ((b.n-e)*b.t)
      (fun i => digit b.w i v * units b.L j x b.h b.t b.cap i) := by
  have width := g.room
  have top := g.top
  have bits := g.bits
  have hw := g.work
  have e' : b.low j + (j+b.top-b.low j) = j+b.top :=
    Nat.add_sub_of_le (by unfold low; omega)
  have h (i : ℕ) := rateBits (g.width _ (Nat.mod_lt i g.lanes)) b.L
    ((2*x+1)*2^(10-j)+i/b.t) j x b.h
  rw [weighted,stackEq g j x hj]
  refine packedProduct (by omega) (by omega) (by omega) ?_ ?_
    (Nat.mul_le_mul_right b.t (Nat.sub_le b.n e)) ok
  · rw [e']
    exact fun i _ => (h i).1
  exact fun i _ => (h i).2

theorem unitSize (g : b.Grid) (j x i : ℕ) (hj : j ≤ 10) :
    units b.L j x b.h b.t b.cap i < 32768 := by
  have bits := g.bits
  have hl := rateBits (g.width _ (Nat.mod_lt i g.lanes)) b.L
    ((2*x+1)*2^(10-j)+i/b.t) j x b.h
  exact hl.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+b.top ≤ 15))

def values (b : Batch) (e v i : ℕ) :=
  let j := (decode e).1
  let x := (decode e).2
  rounded j x b.p (2^b.shift) (units b.L j x b.h b.t b.cap i) (digit b.w i v)

theorem decodeAge (e : ℕ) : (decode e).1 ≤ 10 := Nat.sub_le _ _

theorem costEq (g : b.Grid) (ok : b.fits e v = true) :
    b.cost e v = b.allow (vec b.w ((b.n-e)*b.t) (b.values e v)) (decode e).1 := by
  simp only [cost]
  rw [productAt g ok _ (decode e).2 (decodeAge e)]
  rw [combineEq g.p g.price g.shift g.work (fun i _ => unitSize g _ _ i (decodeAge e)) ok]
  rfl

theorem valueSize (g : b.Grid) (ok : b.fits e v = true) (i : ℕ) :
    b.values e v i < 2^(b.work+10) := by
  have hw := g.work
  have h := (guardIff (by omega : 0 < b.w) (by omega : b.work ≤ b.w)).mp ok
  exact roundedSize g.p g.price g.shift (unitSize g _ _ _ (decodeAge e)) (h.2 i) _ _

theorem costBound (g : b.Grid) (ok : b.fits e v = true) :
    Below b.w (2^(b.work+10)) (b.cost e v) := by
  have hw := g.work
  have bd : Below b.w (2^(b.work+10)) (vec b.w ((b.n-e)*b.t) (b.values e v)) :=
    vecBelow (by omega) (fun i _ => valueSize g ok i)
  rw [costEq g ok,allow]
  split
  · exact keepBelow bd _
  exact bd

#print axioms costBound
variable {k m y : ℕ}
theorem pointFee (g : b.Grid) (hk : k < b.t) (hm : b.age k ≤ max 1 m)
    (hy : y ≤ b.last) (lo : 0 < e) (hi : e ≤ y) (ok : b.fits e v = true)
    (z : ℕ) (le : z ≤ digit b.w ((y-e)*b.t+k) v) :
    fee m b.L b.h (b.cap k) b.p y e z ≤ digit b.w ((y-e)*b.t+k) (b.cost e v) := by
  let i := (y-e)*b.t+k
  let j := (decode e).1
  let x := (decode e).2
  have div : i / b.t = y-e := by
    unfold i
    rw [mul_comm,Nat.mul_add_div g.lanes,Nat.div_eq_of_lt hk,add_zero]
  have modEq : i % b.t = k := by
    unfold i
    rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
  have ilt : i < (b.n-e)*b.t := by
    have h := Nat.mul_le_mul_right b.t (show y-e+1 ≤ b.n-e by unfold n; omega)
    rw [Nat.succ_mul] at h
    unfold i
    omega
  have back : (2*x+1)*2^(10-j) = e :=
    decodeBack lo (hi.trans hy |>.trans_lt g.last)
  have price : units b.L j x b.h b.t b.cap i = paid b.L y j x b.h 0 (b.cap k) := by
    rw [units,div,modEq,back,Nat.add_sub_of_le hi]
  have width := g.work
  have big (d) (_ : d < (b.n-e)*b.t) : b.values e v d < 2^b.w :=
    (valueSize g ok d).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine (feeLe m b.L b.h (b.cap k) b.p y e z _ (2^b.shift) g.p (by positivity) le).trans ?_
  change (if m ≤ j then rounded j x b.p (2^b.shift) (paid b.L y j x b.h 0 (b.cap k))
    (digit b.w i v) else 0) ≤ digit b.w i (b.cost e v)
  split
  · rename_i age
    have allowed : b.keep (i%b.t) j = true := by
      rw [keep,modEq,decide_eq_true_eq]
      omega
    have all : i < b.n*b.t := ilt.trans_le (Nat.mul_le_mul_right b.t (Nat.sub_le _ _))
    rw [costEq g ok,allow]
    have eq : digit b.w i (vec b.w ((b.n-e)*b.t) (b.values e v)) =
        rounded j x b.p (2^b.shift) (paid b.L y j x b.h 0 (b.cap k)) (digit b.w i v) := by
      rw [digitVec big ilt,←price]
      rfl
    split
    · rw [maskKeeps (by omega) g.lanes _ all allowed,eq]
    rw [eq]
  exact Nat.zero_le _

#print axioms pointFee
end Uniform2754.SideEval.Wide.Batch
