import Uniform2754ChainWarmProofTraceTable

namespace WarmCore
set_option maxHeartbeats 40000000
set_option maxRecDepth 12000

def same (r n : Nat) : Bool :=
  (List.range n).all fun i =>
    let x := r >>> (120*i)
    line x 2 == line x 4

def flat (a : Book) : Bool :=
  (List.finRange 16).all fun i => same (a i).rows (a i).size

theorem shiftTerm (r f k m t i : Nat)
    (e : line (r >>> (120*i)) 2 = line (r >>> (120*i)) 4) :
    term r f i k m t = term r f i k (m+t) 0 := by
  simp only [term,e,Nat.pow_add,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc]

theorem shiftTotal (r f k m t n : Nat) (h : same r n = true) :
    total r f k m t n = total r f k (m+t) 0 n := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)),shiftTerm _ _ _ _ _ n (h n (by omega))]

theorem shiftMass (a : Book) (k m t : Nat) (i : Fin 16) (z : Int) (h : flat a = true) :
    mass a k m t i z = mass a k (m+t) 0 i z := by
  simp only [flat,List.all_eq_true] at h
  have e (j : Fin 16) : total (a j).rows (a j).freq k m t (a j).size =
      total (a j).rows (a j).freq k (m+t) 0 (a j).size := shiftTotal _ _ _ _ _ _ (h j (by simp))
  simp only [mass,e]

theorem flatRow {a b : Book} (ha : flat a = true) (hb : flat b = true)
    (q n v : Nat) (pay : init a b v q (q-n) n 0 = true) :
    rowOK (init a b) q n (fun _ => v) = true := by
  simp only [rowOK,List.all_eq_true,List.mem_range]
  intro t ht
  unfold init checkAt
  simp only [shiftMass a (q-n) (n-t) t _ _ ha,shiftMass b (q-n) (n-t) t _ _ hb,den,
    show n-t+t=n by omega]
  exact pay

theorem a16 : flat book16_1_0 = true := by decide +kernel
theorem b16 : flat book16_1_2 = true := by decide +kernel
theorem a32 : flat book32_1_0 = true := by decide +kernel
theorem b32 : flat book32_1_2 = true := by decide +kernel
#print axioms flatRow

def flatSheet : List Nat → Sheet
  | [] => fun _ _ => 0
  | v :: vs => put vs.length (fun _ => v) (flatSheet vs)

def flatChecks (a b : Book) (q : Nat) : List Nat → Bool
  | [] => true
  | v :: vs => init a b v q (q - vs.length) vs.length 0 && flatChecks a b q vs

theorem flatLayer_aux {a b : Book} (ha : flat a = true) (hb : flat b = true) (q : Nat) :
    ∀ (vs : List Nat), flatChecks a b q vs = true →
      allBefore (fun n row => rowOK (init a b) q n row = true) vs.length (flatSheet vs) := by
  intro vs
  induction vs with
  | nil =>
    intro _ n hn
    exact False.elim (Nat.not_lt_zero n hn)
  | cons v vs ih =>
    intro h
    simp only [flatChecks, Bool.and_eq_true] at h
    exact addOK (P := fun n row => rowOK (init a b) q n row = true)
      (k := vs.length) (x := fun _ => v) (v := flatSheet vs)
      (flatRow ha hb q vs.length v h.1) (ih h.2)

theorem flatLayer {a b : Book} (ha : flat a = true) (hb : flat b = true)
    (q : Nat) (vs : List Nat) (hlen : vs.length = q + 1)
    (hok : flatChecks a b q vs = true) :
    layerOK (init a b) q (flatSheet vs) := by
  unfold layerOK
  rw [← hlen]
  exact flatLayer_aux ha hb q vs hok

theorem flatLayerOK {a b : Book} (ha : flat a = true) (hb : flat b = true)
    (q : Nat) (vs : List Nat) (hlen : vs.length = q + 1 := by rfl)
    (hok : flatChecks a b q vs = true := by decide +kernel) :
    layerOK (init a b) q (flatSheet vs) := flatLayer ha hb q vs hlen hok

#print axioms flatLayer
