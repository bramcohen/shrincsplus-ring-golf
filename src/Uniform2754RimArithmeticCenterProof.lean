import Uniform2754RimArithmeticCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

theorem centerAvoid_eq (g : GuardRank) (mask : ℕ) {A B : ℕ}
    (ha : A ∈ turns) (hb : B ∈ turns) :
    avoid g A B (fun u => [(u,1-u)]) mask = centerAvoid g mask := by
  unfold avoid centerAvoid
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  have unit (p : Cut) (v : ℕ) :
      ([p].filter fun t => (hits g q A B v t).zipIdx.all
        (fun z => !(z.1 && mask.testBit z.2))).length =
      (passed (hits g q A B v p) mask).toNat := by
    change ([p].filter fun t => passed (hits g q A B v t) mask).length = _
    cases h : passed (hits g q A B v p) mask <;> simp [h]
  simp only [turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,unit]
  simp [turns] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [hits] <;> left <;> ring

theorem guards_center (u : Cut) (c : ℕ) : guards u c 0 = centerGuard c := by
  rw [guards_eq_sieve,Nat.sub_zero]
  unfold sieve centerGuard
  refine congrArg (fun x : ℤ => x * 1020^(78-c)) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have h0 : 0 ∈ turns := by decide
  have h1 : 1 ∈ turns := by decide
  simp only [turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    pow_zero,mul_one,centerAvoid_eq _ _ h0 h0,centerAvoid_eq _ _ h0 h1,
    centerAvoid_eq _ _ h1 h0,centerAvoid_eq _ _ h1 h1,sift]
  ring

def bits (p : Pattern) : List Bool := p.map Prod.fst

theorem run_bits (hs : List ℕ) (u : Cut) (g : List Bool → ℤ) :
    runSlots hs u (fun p _ _ => g (bits p)) = selections hs.length g := by
  induction hs generalizing u g with
  | nil => rfl
  | cons H hs ih =>
    rw [runSlots]
    have e (s : Sym) (v : Cut) :
        runSlots hs v (fun p _ _ => g (bits (s::p))) =
        selections hs.length (fun p => g (s.1::p)) :=
      ih v (fun p => g (s.1::p))
    simp only [e]
    exact slot_total H u (fun x => selections hs.length (fun p => g (x::p)))

theorem clear_bits (p : Pattern) (i : ℕ) (t v : Word) :
    clears i (blank (bits p)) t v = clears i p t v := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih =>
    change clears i ((s.1,false,false)::blank (bits p)) t v = _
    simp only [clears,ih]

theorem depart_bits (p : Pattern) (i : ℕ) (t v : Word) :
    depart i (blank (bits p)) t v = depart i p t v := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih =>
    change depart i ((s.1,false,false)::blank (bits p)) t v = _
    have e : (blank (bits p)).length = p.length := by simp [blank,bits]
    simp only [depart,ih,e]

theorem kernel_bits (p : Pattern) (c i : ℕ) :
    kernel (blank (bits p)) c 0 i = kernel p c 0 i := by
  have e (t : Word) (k : ℕ) :
      Nat.choose 0 k * x 0 (blank (bits p)) t ^ (0-k) * y 0 (blank (bits p)) t ^ k =
      Nat.choose 0 k * x 0 p t ^ (0-k) * y 0 p t ^ k := by
    cases k with
    | zero => simp
    | succ k => simp
  simp only [kernel,coeff,e,a,b,lose,exits,clear_bits,depart_bits]

theorem center_row (A : ℕ) (T : Moments) (U : ℕ → ℤ)
    (hT : ∀ v i, T v i 0 = U i) (p : Pattern) (v : Cut) (d c : ℕ) :
    contract A T p v d c 0 =
      ((List.range (c+1)).map fun i => (kernel p c 0 i : ℤ) * U i).sum := by
  simp [contract,hT]

theorem center_block (hs : List ℕ) (len : hs.length = 4) (A : ℕ)
    (T : Moments) (U : ℕ → ℤ) (hT : ∀ v i, T v i 0 = U i) (u : Cut) (c : ℕ) :
    block hs A T u c 0 = centerStep U c := by
  simp only [block,center_row A T U hT]
  rw [run_sum hs u (List.range (c+1)) (fun i p _ _ => (kernel p c 0 i : ℤ) * U i)]
  unfold centerStep centerKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have r := run_bits hs u (fun p => (kernel (blank p) c 0 i : ℤ))
  simp only [kernel_bits,len] at r
  rw [show (fun p _ _ => (kernel p c 0 i : ℤ) * U i) =
        (fun p (_ : Cut) (_ : ℕ) => U i * (kernel p c 0 i : ℤ)) by
          funext; ring]
  rw [run_mul hs u (U i) (fun p _ _ => (kernel p c 0 i : ℤ)),r,mul_comm]

theorem numerator_center (c : ℕ) :
    numerator c 0 = centerStep (centerStep centerGuard) c :=
  center_block [9,8,7,6] rfl 179 later (centerStep centerGuard)
    (center_block [5,4,3,2] rfl 56 guards centerGuard guards_center) (0,0) c

#print axioms numerator_center
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
