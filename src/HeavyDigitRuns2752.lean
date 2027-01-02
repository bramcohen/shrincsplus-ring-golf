import HeavyDigitProduct2752
import HeavyInventory2752
import HeavyLaneLinear2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Packed

set_option maxHeartbeats 1300000

def index (w c r : ℕ) := w*(w-1-c)+(w-1-r)

theorem index_step {w c r : ℕ} (le : c+r+1 < w) :
    w ≤ index w c r ∧ index w c r - 1 = index w c (r+1) ∧
    index w c r - w = index w (c+1) r := by
  unfold index
  rw [show w-1-c = w-1-(c+1)+1 by omega, Nat.mul_succ]
  omega

def Mix.lane (m : Mix) : Lane := ⟨m.a/2048, m.c/2048, m.b/2048⟩

def Represents (B w D x : ℕ) (F : ℕ → ℕ → ℚ) :=
  ∀ c r, c+r < w → (digit B x (index w c r) : ℚ) = D * F c r

theorem fold_digit {B w D u x : ℕ} {F : ℕ → ℕ → ℚ} (pos : 0 < B)
    (bound : Bounded B x u) (rep : Represents B w D x F)
    (xs : List Mix) (ok : ∀ m ∈ xs, m.small) (fit : u*4096^xs.length < B)
    (c r : ℕ) (le : c+r+xs.length < w) :
    (digit B (Mix.product B w xs * x) (index w c r) : ℚ) =
      D * 2048^xs.length * applyLanes id F (xs.map Mix.lane) c r := by
  induction xs generalizing c r with
  | nil => simpa [Mix.product,applyLanes] using rep c r (by simpa using le)
  | cons m xs ih =>
    rw [List.length_cons,pow_succ,← mul_assoc] at fit
    rw [List.length_cons] at le
    have tail : u*4096^xs.length < B := by omega
    have good : ∀ a ∈ xs, a.small := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    obtain ⟨hw,hr,hc⟩ := index_step (w:=w) (c:=c) (r:=r) (by omega)
    have eq := (Mix.multiply (w:=w) pos (ok m (by simp))
      (Mix.bounded_product w pos bound xs good tail) fit).2 _ hw (by omega)
    rw [show Mix.product B w (m::xs) * x =
        Mix.factor B w m * (Mix.product B w xs * x) by
          simp only [Mix.product,List.map_cons,List.prod_cons,mul_assoc],
      eq,hr,hc,Mix.combine,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      ih good tail c r (by omega), ih good tail c (r+1) (by omega),
      ih good tail (c+1) r (by omega),List.map_cons,List.length_cons,pow_succ,applyLanes]
    simp only [id_eq,Mix.lane]
    ring

def encode (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + B * encode B k (fun i => f (i+1))

theorem digit_encode {B : ℕ} (pos : 0 < B) (k : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < k, f i < B) (i : ℕ) :
    digit B (encode B k f) i = if i < k then f i else 0 := by
  induction k generalizing i f with
  | zero => simp [encode,digit]
  | succ k ih =>
    have lo := h 0 (by omega)
    cases i with
    | zero =>
      simp only [digit,encode,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt lo,Nat.zero_lt_succ,if_true]
    | succ i =>
      rw [digit,encode,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt lo,zero_add]
      simpa only [digit,Nat.succ_lt_succ_iff] using
        ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i

def flat (w : ℕ) (M : ℕ → ℕ → ℕ) (i : ℕ) := M (w-1-i/w) (w-1-i%w)
def table (B w : ℕ) (M : ℕ → ℕ → ℕ) := encode B (w*w) (flat w M)

theorem table_digit {B w u : ℕ} {M : ℕ → ℕ → ℕ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u) (i : ℕ) :
    digit B (table B w M) i = if i < w*w then flat w M i else 0 :=
  digit_encode (by omega) _ _ (fun _ _ => (bound _ _).trans_lt pos) _

theorem table_bound {B u : ℕ} (w : ℕ) {M : ℕ → ℕ → ℕ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u) : Bounded B (table B w M) u := by
  intro i
  rw [table_digit pos bound]
  split
  · exact bound _ _
  · exact Nat.zero_le _

theorem table_rep {B w u D : ℕ} {M : ℕ → ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u)
    (agree : ∀ c r, c+r < w → (M c r : ℚ) = D * F c r) :
    Represents B w D (table B w M) F := by
  intro c r h
  have i := Nat.mul_le_mul_left w (show w-1-c+1 ≤ w by omega)
  rw [Nat.mul_succ] at i
  have low : w-1-r < w := by omega
  have hw : 0 < w := by omega
  rw [table_digit pos bound,if_pos (show index w c r < w*w by unfold index; omega),
    flat,index,add_comm (w*(w-1-c)),Nat.add_mul_div_left _ _ hw,
    Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    show w-1-(w-1-c)=c by omega,show w-1-(w-1-r)=r by omega]
  exact agree c r h

def runs (C R O : Mix) (n a c : ℕ) :=
  List.replicate c C ++ List.replicate (a-c) R ++ List.replicate (n-a) O

def powers (B w : ℕ) (C R O : Mix) (n a c : ℕ) :=
  Mix.factor B w C ^ c * Mix.factor B w R ^ (a-c) * Mix.factor B w O ^ (n-a)

theorem runs_power (B w : ℕ) (C R O : Mix) (n a c : ℕ) :
    Mix.product B w (runs C R O n a c) = powers B w C R O n a c := by
  simp [Mix.product,runs,powers,List.prod_replicate]

theorem group_digit {n a c B D u x : ℕ} {F : ℕ → ℕ → ℚ}
    (C R O : Mix) (hc : C.small) (hr : R.small) (ho : O.small)
    (ca : c ≤ a) (an : a ≤ n) (fit : u*4096^n < B) (pos : 0 < D)
    (bound : Bounded B x u) (rep : Represents B (n+2) D x F) (i : ℕ) (hi : i ≤ 1) :
    applyLanes id F (grouped C.lane R.lane O.lane n a c) i 0 =
      (digit B (powers B (n+2) C R O n a c * x) (index (n+2) i 0) : ℚ) /
        ((D:ℚ)*2048^n) := by
  have ok : ∀ m ∈ runs C R O n a c, m.small := by
    intro m hm
    simp only [runs,List.mem_append,List.mem_replicate] at hm
    rcases hm with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact hc
    · exact hr
    · exact ho
  have len : (runs C R O n a c).length = n := by
    simp only [runs,List.length_append,List.length_replicate]
    omega
  have h := fold_digit (by omega : 0 < B) bound rep _ ok (by rw [len]; exact fit)
    i 0 (by rw [len]; omega)
  rw [runs_power,len] at h
  apply (eq_div_iff (by positivity : (D:ℚ)*2048^n ≠ 0)).mpr
  rw [mul_comm, h]
  simp [runs,grouped]

end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
