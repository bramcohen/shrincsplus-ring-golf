import RetainLaneSupport2752

namespace RetainPacked2752.LaneSupport
set_option autoImplicit false
set_option maxHeartbeats 120000

theorem coldFits (q : Nat) (d : Fin 4) (w : State) (a b c e : Bool)
    (ok : allowed q d w false false a b c e = true) :
    Fits (q-w.k-w.x) (coldPack q d w a b c e) := by
  simp only [allowed, decide_eq_true_eq] at ok
  let n := q-w.k-w.x
  let y := min w.y (n-c.toNat-e.toNat)
  let z := min (if d.val ≤ 1 then w.z else 0) (n-y)
  have ha : a.toNat+b.toNat ≤ y := by unfold y n; omega
  have hc : c.toNat+e.toNat ≤ z := by unfold z y n; omega
  have hs : y+z ≤ n := by unfold z y n; omega
  have h := product (fits_factor 1 1 (n-y-z) (by decide))
    (product (fits_factor 1 2 (z-c.toNat-e.toNat) (by decide))
    (product (fits_factor 1 4 c.toNat (by decide))
    (product (fits_factor 1 8 e.toNat (by decide))
    (product (fits_factor 2 2 (y-a.toNat-b.toNat) (by decide))
    (product (fits_factor 4 4 a.toNat (by decide))
    (product (fits_factor 8 8 b.toNat (by decide)) unit))))))
  have he : n-y-z+(z-c.toNat-e.toNat+(c.toNat+(e.toNat+
      (y-a.toNat-b.toNat+(a.toNat+(b.toNat+0)))))) = n := by clear h ok; omega
  rw [he] at h
  simpa only [coldPack, List.prod_cons, List.prod_nil, Nat.sub_zero, z, y, n] using h

private theorem listFits (x a b c : Nat) (h : Fits x (a*(b*(c*1)))) : Fits x [a,b,c].prod := by
  simp only [List.prod_cons, List.prod_nil]
  exact h

private theorem fitsHotProduct (x i j a : Nat) (ok : i+j ≤ x) (hb : a+8 ≤ 16) :
    Fits x [factor 2 2 (x-i-j), factor 4 4 i, factor a 8 j].prod := by
  apply listFits
  have he : x-i-j+(i+(j+0)) = x := by omega
  exact Eq.mp (congrArg (fun n => Fits n
      (factor 2 2 (x-i-j) * (factor 4 4 i * (factor a 8 j * 1)))) he)
    (product (fits_factor 2 2 (x-i-j) (by decide))
      (product (fits_factor 4 4 i (by decide)) (product (fits_factor a 8 j hb) unit)))

private theorem choiceSmall (quiet : Bool) : (if quiet then 0 else 8) + 8 ≤ 16 := by
  cases quiet <;> decide

theorem hotFits (w : State) (i j quiet : Bool) (ok : i.toNat+j.toNat ≤ w.x) :
    Fits w.x (hotPack w i j quiet) := by
  exact fitsHotProduct w.x i.toNat j.toNat (if quiet then 0 else 8) ok (choiceSmall quiet)

private theorem maxZero (f : Bool → Nat) (h : ∀ a, f a = 0) : both f = 0 := by
  rw [both, h false, h true]
  rfl

theorem coldZero (q : Nat) (d : Fin 4) (w : State) {x y : Nat}
    (lo : q-w.k-w.x < x+y) (hi : x+y ≤ 28) : cold q d w x y = 0 := by
  apply maxZero; intro a
  apply maxZero; intro b
  apply maxZero; intro c
  apply maxZero; intro e
  split
  next ok => exact absent (coldFits q d w a b c e ok) lo hi
  next => rfl

theorem hotZero (q : Nat) (d : Fin 4) (w : State) (quiet : Bool) {x y : Nat}
    (lo : w.x < x+y) (hi : x+y ≤ 28) : hot q d w quiet x y = 0 := by
  apply maxZero; intro i
  apply maxZero; intro j
  split
  next ok =>
    simp only [allowed, decide_eq_true_eq] at ok
    have h (s : Bool) := absent (hotFits w i j s ok.1.1) lo hi
    simp [h]
  next => rfl

end RetainPacked2752.LaneSupport
