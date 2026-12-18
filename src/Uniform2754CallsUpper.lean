import Uniform2754CallsAddress

/-! Packed kind-six joins and the unmerged layer-zero offer, following
Alias29SrContext.wireBgsMerkle and Alias29JointWord.wireHWots. The
position fits in 40 bits, with zero bucket, layer, nonce and counter. -/
namespace Uniform2754.Calls.Wire
set_option maxHeartbeats 400000
set_option exponentiation.threshold 600

abbrev Place := Fin (2^40)

def widen (p : Place) : Position := ⟨p.val,by omega⟩

inductive Channel where
  | merge (height : Fin 5) (index : Fin 32)
  | offer
  deriving DecidableEq

def header (p : Place) (x y : Label) : Channel → Nat
  | .merge h i => 6*2^8 + i.val*2^16 + h.val*2^28 + (hi x).val*2^40 + (hi y).val*2^41
  | .offer => 4 + (p.val%512)*2^12 + (hi x).val*2^48 + (hi y).val*2^49

def second (p : Place) : Channel → Nat
  | .merge .. => p.val
  | .offer => p.val / 512

def upper (p : Place) (c : Channel) (x y : Label) : Nat :=
  header p x y c + second p c * 2^64 + (lo x).val * 2^128 + (lo y).val * 2^256

theorem header_bound (p : Place) (x y : Label) (c : Channel) :
    header p x y c < 2^64 ∧ second p c < 2^64 := by
  cases c <;> simp only [header,second] <;> constructor <;> omega

theorem upper_bound (p : Place) (c : Channel) (x y : Label) : upper p c x y < 2^512 := by
  obtain ⟨a,b⟩ := header_bound p x y c
  unfold upper
  omega

private theorem split_field {a b c d m : Nat} (ha : a < m) (hc : c < m)
    (e : a + b*m = c + d*m) : a = c ∧ b = d := by
  have h := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at h
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (Nat.add_left_cancel e)⟩

private theorem high {p q : Place} {c d : Channel} {x y u v : Label}
    (e : header p x y c = header q u v d) (b : second p c = second q d) :
    p = q ∧ c = d ∧ (hi x).val = (hi u).val ∧ (hi y).val = (hi v).val := by
  cases c <;> cases d <;> simp only [header,second] at e b
  · obtain ⟨e,y⟩ := split_field (by omega) (by omega) e
    obtain ⟨e,x⟩ := split_field (by omega) (by omega) e
    obtain ⟨e,h⟩ := split_field (by omega) (by omega) e
    exact ⟨Fin.ext b,by congr 1 <;> apply Fin.ext <;> omega,x,y⟩
  · omega
  · omega
  · obtain ⟨e,y⟩ := split_field (by omega) (by omega) e
    obtain ⟨e,x⟩ := split_field (by omega) (by omega) e
    exact ⟨Fin.ext (by omega),rfl,x,y⟩

private theorem recover {x y : Label} (h : (hi x).val = (hi y).val)
    (l : (lo x).val = (lo y).val) : x = y := by
  apply Fin.ext
  simp only [hi,lo] at h l
  omega

theorem upper_unique {p q : Place} {c d : Channel} {x y u v : Label}
    (e : upper p c x y = upper q d u v) :
    p = q ∧ c = d ∧ x = u ∧ y = v := by
  obtain ⟨a,b⟩ := header_bound p x y c
  obtain ⟨f,g⟩ := header_bound q u v d
  unfold upper at e
  obtain ⟨e,yl⟩ := split_field (by omega) (by omega) e
  obtain ⟨e,xl⟩ := split_field (by omega) (by omega) e
  obtain ⟨e,t⟩ := split_field a f e
  obtain ⟨p,c,xh,yh⟩ := high e t
  exact ⟨p,c,recover xh xl,recover yh yl⟩

theorem upper_ring (p : Place) (c : Channel) (x y : Label) (s : Ring) :
    upper p c x y ≠ s.packet := by
  cases c <;> unfold upper Ring.packet <;> simp only [header] <;> omega

theorem upper_root (p : Place) (c : Channel) (x y : Label) (s : Root) :
    upper p c x y ≠ s.packet := by
  cases c <;> unfold upper Root.packet <;> simp only [header] <;> omega

#print axioms upper_unique
#print axioms upper_ring
#print axioms upper_root
end Uniform2754.Calls.Wire
