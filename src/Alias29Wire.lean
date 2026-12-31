import Wire131
import Bucket

/-! Alias29 uses the 92-bit split salt and the exact 131-based radices.
These results concern lists of digits and bytes, not an instruction image. -/
namespace Alias29.Wire
open Alt131 Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 50000

def matchBits (a b : Bool) : List ℕ :=
  let s := a.toNat
  let t := b.toNat
  [7] ++ ([6,9,9,4,4].take (3+s+t)).reverse ++
  [0,5,5,6,7,9,8,6,0] ++ ([6,8,9,7,6,5,4,4].take (8-s)).reverse ++
  [0,5,5,6,7,9,9,6,0] ++ ([8,7,6,4,4,4].take (6-t)).reverse

def path (a b : Bool) := (matchBits a b).map (fun k => 2^(120-k))
theorem all_shapes (a b : Bool) :
    (matchBits a b).sum = 206 ∧ (path a b).length = 36 ∧
    (path a b).prod = 2^4114 := by
  cases a <;> cases b <;> decide +kernel

theorem radices :
    T_MSG = 108098 ∧ radix = 131 * 2^120 ∧
    tail = [1,1,1,1,10,9,10,12,422,509,79,78,79,78,8,1,135] ++ List.replicate 168 131 ∧
    tail.length = 185 ∧ 256^155 < tail.prod ∧ tail.prod < 256^156 ∧
    lowRad.length = 143 ∧ lowRad.prod = 256^2599 ∧ 2599+156 = 2755 ∧
    131*2^119 ≤ 54398*79*2^104 ∧ 131*2^119 ≤ 55563*78*2^104 ∧
    radix ≤ 5*2^19*T_MSG*509*2^80 := by decide +kernel

theorem bytes_read (bs : List (Fin 256)) : bytes bs.length (readLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, readLE, bytes, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt b.isLt, zero_add, ih, List.cons.injEq]
    exact ⟨Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]),rfl⟩

theorem remove_valid {rs xs : List ℕ} {r : ℕ} (i : ℕ) (hi : i ≤ rs.length)
    (v : valid (put i r rs) xs = true) :
    ∃ x ys, x < r ∧ valid rs ys = true ∧ xs = put i x ys := by
  induction i generalizing rs xs with
  | zero =>
    cases xs with
    | nil => simp [put,valid] at v
    | cons x ys =>
      obtain ⟨a,b⟩ := valid_cons.mp v
      exact ⟨x,ys,a,b,rfl⟩
  | succ i ih =>
    cases rs with
    | nil => simp at hi
    | cons a rs =>
      cases xs with
      | nil => simp [put,valid] at v
      | cons b xs =>
        obtain ⟨h,t⟩ := valid_cons.mp v
        obtain ⟨x,ys,hx,vy,rfl⟩ := ih (rs := rs) (by simpa using hi) t
        exact ⟨x,b::ys,hx,valid_cons.mpr ⟨h,vy⟩,rfl⟩

def Good (f : Fields) : Prop :=
  f.r < 2^92 ∧ valid lowFields f.low = true ∧ valid highFields f.high = true

theorem forward {f : Fields} (h : Good f) :
    (pack f).length = 2755 ∧ unpack (pack f) = some f :=
  all_salts f h.1 h.2.1 h.2.2

theorem top_cut (s y u : ℕ) :
    checkedJoin s y u = some (rebuild s y u) ↔
    u < Bucket.Q ∨ u = Bucket.Q ∧ Bucket.rem5 s y < 2 := by
  rw [Bucket.succeeds]
  unfold Bucket.count
  split <;> omega

theorem unpad {rs xs : List ℕ} (h : valid (1::rs) xs = true) :
    ∃ ys, valid rs ys = true ∧ xs = 0 :: ys := by
  cases xs with
  | nil => simp [valid] at h
  | cons x ys =>
    obtain ⟨a,b⟩ := valid_cons.mp h
    exact ⟨ys,b,by rw [show x = 0 by omega]⟩

theorem restore_valid {lo hi : List ℕ} (l : valid lowRad lo = true)
    (h : valid tail hi = true) :
    Good (restore lo hi) ∧ lows (restore lo hi) = lo ∧ highs (restore lo hi) = hi := by
  rw [show lowRad = put 141 (2^88) (put 134 16 lowFields) by decide +kernel] at l
  rw [show tail = 1::1::1::1::put 11 1 highFields by decide +kernel] at h
  obtain ⟨a,xs,ha,vx,rfl⟩ := remove_valid 141 (by decide +kernel) l
  obtain ⟨b,ys,hb,vy,rfl⟩ := remove_valid 134 (by decide +kernel) vx
  obtain ⟨w1,h1,rfl⟩ := unpad h
  obtain ⟨w2,h2,rfl⟩ := unpad h1
  obtain ⟨w3,h3,rfl⟩ := unpad h2
  obtain ⟨w4,h4,rfl⟩ := unpad h3
  obtain ⟨c,zs,hc,vz,rfl⟩ := remove_valid 11 (by decide +kernel) h4
  have hc0 : c = 0 := by omega
  subst c
  let f : Fields := ⟨ys,zs,a + b*2^88⟩
  have hr : f.r < 2^92 := by dsimp [f]; omega
  have hl : lows f = put 141 a (put 134 b ys) := by
    unfold lows
    rw [show f.r % 2^88 = a by dsimp [f]; omega,
      show f.r / 2^88 % 16 = b by dsimp [f]; omega]
  have hh : highs f = 0::0::0::0::put 11 0 zs := by
    unfold highs
    rw [Nat.div_eq_of_lt hr]
    rfl
  rw [← hl, ← hh, restore_ok f hr (by rw [hl]; exact
    (show valid lowRad _ = true from by rw [show lowRad = put 141 (2^88) (put 134 16 lowFields) by decide +kernel]; exact l))
    (by rw [hh, show tail = 1::1::1::1::put 11 1 highFields by decide +kernel]
        exact valid_cons.mpr ⟨by decide,valid_cons.mpr ⟨by decide,valid_cons.mpr
          ⟨by decide,valid_cons.mpr ⟨by decide,h4⟩⟩⟩⟩)]
  exact ⟨⟨hr,vy,vz⟩,rfl,rfl⟩

theorem reverse {bs : List (Fin 256)} {f : Fields} (h : unpack bs = some f) :
    Good f ∧ pack f = bs := by
  unfold unpack at h
  split at h
  · rename_i size
    dsimp only at h
    cases e : decodeChecked tail (readLE bs / 256^2599) with
    | none => rw [e] at h; cases h
    | some ys =>
      rw [e,Option.map_some,Option.some.injEq] at h
      subst f
      have hv : readLE bs % 256^2599 < lowRad.prod := by
        rw [lowSize]; exact Nat.mod_lt _ (by positivity)
      have ve : encode tail ys = readLE bs / 256^2599 ∧ valid tail ys = true := by
        unfold decodeChecked at e
        split at e
        · rename_i hlt
          cases e
          exact ⟨encode_decode hlt,valid_decode hlt⟩
        · cases e
      obtain ⟨enc,vy⟩ := ve
      obtain ⟨g,lo,hi⟩ := restore_valid (valid_decode hv) vy
      refine ⟨g,?_⟩
      rw [pack,lo,hi,enc,encode_decode hv,Nat.mod_add_div,← size,bytes_read]
  · cases h

theorem path_encode (a b : Bool) {xs : List ℕ} (h : valid (path a b) xs = true) :
    encode (path a b) xs < 2^4114 ∧ decode (path a b) (encode (path a b) xs) = xs :=
  ⟨by rw [← (all_shapes a b).2.2]; exact encode_lt h,decode_encode h⟩

theorem path_decode (a b : Bool) {v : ℕ} (h : v < 2^4114) :
    valid (path a b) (decode (path a b) v) = true ∧
    encode (path a b) (decode (path a b) v) = v := by
  rw [← (all_shapes a b).2.2] at h
  exact ⟨valid_decode h,encode_decode h⟩

theorem reject_iff (bs : List (Fin 256)) :
    unpack bs = none ↔ bs.length ≠ 2755 ∨ tail.prod ≤ readLE bs / 256^2599 := by
  unfold unpack
  by_cases h : bs.length = 2755 <;> simp [h,decodeChecked]

theorem top_exact (s y u x : ℕ) :
    checkedJoin s y u = some x ↔ x < radix ∧ x%524288 = y%524288 ∧
      x/524288/5 = u ∧ residue x y = s%5 := by
  refine ⟨accepted,?_⟩
  rintro ⟨hx,hl,rfl,hr⟩
  unfold checkedJoin
  rw [Bucket.recover s y x hl hr]
  exact if_pos hx

theorem top_inverse {s y q z x : ℕ} (hz : z < T_MSG)
    (h : checkedJoin s y (q*T_MSG+z) = some x) :
    x/524288/5/T_MSG = q ∧ x/524288/5%T_MSG = z ∧ x < radix := by
  obtain ⟨hx,_,hu,_⟩ := accepted h
  rw [hu]
  unfold T_MSG at *
  omega

def leafRad := 131*2^119
def carryRad (i : ℕ) := if i % 2 = 0 then 79 else 78

theorem leaf_radix (i : Fin 4) :
    0 < CT i ∧ leafRad ≤ carryRad i * 2^104 * CT i ∧
    lowFields[135+i.val]? = some (2^104) ∧ highFields[6+i.val]? = some (carryRad i) := by
  fin_cases i <;> decide +kernel

def leaf (i : Fin 4) (q c : ℕ) :=
  if q * CT i + c < leafRad then some (q * CT i + c) else none

theorem leaf_forward (i : Fin 4) {x : ℕ} (hx : x < leafRad) :
    x / CT i < carryRad i * 2^104 ∧ leaf i (x / CT i) (x % CT i) = some x := by
  have p := leaf_radix i
  refine ⟨(Nat.div_lt_iff_lt_mul p.1).mpr (hx.trans_le p.2.1),?_⟩
  rw [leaf, Nat.div_add_mod' x (CT i), if_pos hx]

theorem leaf_reverse (i : Fin 4) {q c x : ℕ} (hc : c < CT i)
    (h : leaf i q c = some x) :
    x < leafRad ∧ x / CT i = q ∧ x % CT i = c := by
  unfold leaf at h
  split at h
  · cases h
    rw [Nat.mul_comm q, Nat.add_comm _ c, Nat.add_mul_div_left _ _ (leaf_radix i).1,
      Nat.div_eq_of_lt hc,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    exact ⟨by rw [Nat.mul_comm (CT i) q];omega,rfl,rfl⟩
  · contradiction

theorem chain_offsets (i : Fin 133) :
    lowFields[i.val]? = some (2^120) ∧
    highFields[11+i.val]? = some (if i.val = 0 then 135 else 131) := by
  revert i; decide +kernel

theorem chain_split (r x : ℕ) (h : x < r * 2^121) :
    x / 2^121 < r ∧
    x % 2^120 + 2^120 * (x / 2^120 % 2) + 2^121 * (x / 2^121) = x := by omega

theorem chain_join {a b c r : ℕ} (ha : a < 2^120) (hb : b < 2) (hc : c < r) :
    let x := a + 2^120*b + 2^121*c
    x < r * 2^121 ∧ x % 2^120 = a ∧ x / 2^120 % 2 = b ∧ x / 2^121 = c := by
  dsimp; omega

#print axioms forward
#print axioms reverse
#print axioms top_exact
#print axioms all_shapes

theorem layout :
    lowFields[133]? = some (2^4114) ∧ lowFields[134]? = some 4 ∧
    lowFields[139]? = some (2^80) ∧ lowFields[140]? = some (2^128) ∧
    highFields.take 6 = [10,9,10,12,422,509] ∧ highFields[10]? = some 8 ∧
    highFields.drop 144 = List.replicate 36 131 ∧
    (lowRad.take 135).prod = 2^20078 ∧ (lowRad.take 136).prod = 2^20080 ∧
    (lowRad.take 140).prod = 2^20496 ∧ (lowRad.take 142).prod = 2^20664 :=
  by decide +kernel

theorem top_forward {f : Fields} (g : Good f) {x y : ℕ} (h : ℕ)
    (hx : x < radix) (hy : y < radix) (low : x%524288 = y%524288) :
    let s := residue x y + 5*(h%(2^128/5))
    let recd := insertTop f x
    (pack recd).length = 2755 ∧ unpack (pack recd) = some recd ∧
    readTop (pack recd) s y (x/524288/5%T_MSG) = some x :=
  write_read f g.1 g.2.1 g.2.2 x y h hx hy low

theorem valid_index {rs xs : List ℕ} {i r x : ℕ} (v : valid rs xs = true)
    (hr : rs[i]? = some r) (hx : xs[i]? = some x) : x < r := by
  induction i generalizing rs xs with
  | zero =>
    cases rs <;> cases xs <;> simp_all [valid]
  | succ i ih =>
    cases rs with
    | nil => simp at hr
    | cons a rs =>
      cases xs with
      | nil => simp at hx
      | cons b xs => exact ih (valid_cons.mp v).2 (by simpa using hr) (by simpa using hx)

set_option maxHeartbeats 100000 in
theorem top_reverse {bs : List (Fin 256)} {s y z x : ℕ} (h : readTop bs s y z = some x) :
    ∃ f : Fields, Good f ∧ pack f = bs ∧ hasTop f (x / 524288 / 5 / T_MSG) ∧
      x < radix ∧ y < radix ∧ s < 2^128 ∧ z = x / 524288 / 5 % T_MSG ∧
      x%524288 = y%524288 ∧ residue x y = s%5 := by
  unfold readTop at h
  cases he : unpack bs with
  | none => simp [he] at h
  | some f =>
    cases hl : f.low[139]? with
    | none => simp [he,hl] at h
    | some lo =>
      cases hh : f.high[5]? with
      | none => simp [he,hl,hh] at h
      | some hi =>
        simp [he,hl,hh] at h
        obtain ⟨p,h⟩ := h
        rw [show (1208925819614629174706176 : ℕ) = 2^80 by decide +kernel] at h
        obtain ⟨g,e⟩ := reverse he
        have l := valid_index g.2.1 layout.2.2.1 hl
        obtain ⟨q,d,hx⟩ := top_inverse p.1 h
        obtain ⟨_,low,_,r⟩ := accepted h
        refine ⟨f,g,e,?_,hx,p.2.2,p.2.1,d.symm,low,r⟩
        unfold hasTop
        rw [q,hl,hh,Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt l,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
        exact ⟨rfl,rfl⟩

#print axioms top_forward
#print axioms top_reverse
end Alias29.Wire
-- probe orig032 1231
