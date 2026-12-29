import RetainLanes2752

namespace RetainPacked2752.ColdClip
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536

def block (i j k : Nat) (a b c e : Bool) :=
  [factor 1 1 i, factor 1 2 j, factor 1 4 c.toNat, factor 1 8 e.toNat,
    factor 2 2 k, factor 4 4 a.toNat, factor 8 8 b.toNat].prod

def Check (a b c e : Bool) :=
  ∀ i j k : Fin 6, let n := i.val+j.val+k.val+a.toNat+b.toNat+c.toNat+e.toNat
  n ≤ 5 → ∀ u v : Fin 7, n < u.val+v.val → u.val+v.val ≤ 6 →
    coeff (block i.val j.val k.val a b c e) u.val v.val = 0

theorem one (a b c e : Bool) (ok : Check a b c e) (d : Fin 4) (w : State)
    (u v : Nat) (hi : u+v ≤ 6) (lo : 6-w.k-w.x < u+v)
    (yes : allowed 6 d w false false a b c e = true) :
    coeff (coldPack 6 d w a b c e) u v = 0 := by
  simp only [allowed, decide_eq_true_eq] at yes
  let n := 6-w.k-w.x
  let y := min w.y (n-c.toNat-e.toNat)
  let z := min (if d.val ≤ 1 then w.z else 0) (n-y)
  have ha : a.toNat+b.toNat ≤ y := by unfold y n; omega
  have hc : c.toNat+e.toNat ≤ z := by unfold z y n; omega
  have hs : y+z ≤ n := by unfold z y n; omega
  let i := n-y-z
  let j := z-c.toNat-e.toNat
  let k := y-a.toNat-b.toNat
  have he : i+j+k+a.toNat+b.toNat+c.toNat+e.toNat = n := by unfold i j k; omega
  have hn : n < u+v := lo
  have h := ok ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  dsimp only at h
  exact h (by omega) ⟨u,by omega⟩ ⟨v,by omega⟩ (by dsimp; omega) hi

theorem both_zero (f : Bool → Nat) (h : ∀ a, f a = 0) : both f = 0 := by
  rw [both, h false, h true]
  rfl

theorem cold_zero (ok : ∀ a b c e, Check a b c e) (d : Fin 4) (w : State)
    (u v : Nat) (hi : u+v ≤ 6) (lo : 6-w.k-w.x < u+v) :
    cold 6 d w u v = 0 := by
  apply both_zero
  intro a
  apply both_zero
  intro b
  apply both_zero
  intro c
  apply both_zero
  intro e
  split
  · exact one a b c e (ok a b c e) d w u v hi lo (by assumption)
  · rfl

end RetainPacked2752.ColdClip
