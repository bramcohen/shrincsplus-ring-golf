import Uniform2754ChainFootprintFourthTag

/-! Sum over both flags and all binomial splits before applying the pooled invoice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
open Finset Sparse
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

abbrev Cells := ℕ → Bool → ℕ → Bool → ℕ → ℕ → ℕ

def Matches (A : Deck) (N : ℕ) (G : Cells) :=
  ∀ k d i e s, k+d ≤ N → e ≤ d → s ≤ k+d →
    (∑ o : Bool, G k i d o e s) =
      let g := atCell A N k e (d-e) i true
      g 0 s + 2*g 1 s + g 2 s

def price (F : Rates) (u b n k r : ℕ) (i : Bool) (J : ℕ → ℕ → ℕ) :=
  let L := Packed.pool u b n k r
  ∑ d ∈ range (n-k+1), Blend.weight u b n k L d *
    ∑ s ∈ range (k+d+1), F k d i s * J (k+d) s

def unpacked (G : Cells) (u b n k r : ℕ) (i : Bool) (J : ℕ → ℕ → ℕ) :=
  let L := Packed.pool u b n k r
  let R := Packed.base L
  let Z := Packed.packed L n
  ∑ d ∈ range (L.length+1), den u b^(n-d)*((16*Paths.radix b)^(n-(k+d)) *
    ∑ o : Bool, ∑ e ∈ range (d+1), _root_.Alias29.Radix.unpack R Z (Kernel.slot n d e) *
      ∑ s ∈ range (min 29 (k+d+1)), G k i d o e s * J (k+d) s)

theorem dot_eq (A : Deck) (N : ℕ) (G : Cells) (F : Rates)
    (ok : Direct A N F) (fit : Matches A N G)
    (k d : ℕ) (i : Bool) (J w : ℕ → ℕ) (q : ℕ) (hk : k+d ≤ N)
    (hw : ∀ e ≤ d, w e = q*d.choose e) :
    (∑ o : Bool, ∑ e ∈ range (d+1), w e *
        ∑ s ∈ range (k+d+1), G k i d o e s * J s) =
      q * ∑ s ∈ range (k+d+1), F k d i s * J s := by
  have each_e (e : ℕ) :
      (∑ o : Bool, w e * ∑ s ∈ range (k+d+1), G k i d o e s * J s) =
      w e * ∑ s ∈ range (k+d+1), (∑ o : Bool, G k i d o e s) * J s := by
    rw [←mul_sum,sum_comm]
    simp only [sum_mul]
  rw [sum_comm]
  simp only [each_e]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have bound := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [ok k d i s hk bound,last,mixN,sum_mul,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp he)
  rw [hw e le,fit k d i e s hk le bound]
  simp only [mul_assoc]

theorem unpacked_eq (A : Deck) (N : ℕ) (G : Cells) (F : Rates)
    (ok : Direct A N F) (fit : Matches A N G) (u b n k r : ℕ) (i : Bool)
    (J : ℕ → ℕ → ℕ) (lo : n ≤ N) (hi : n ≤ 28) (hr : k+r ≤ n) :
    unpacked G u b n k r i J = price F u b n k r i J := by
  let L := Packed.pool u b n k r
  obtain ⟨len,sym⟩ := Blend.pool_shape u b n k r hr
  have hl : L.length ≤ n := by rw [show L.length=n-k from len]; omega
  have wt := (Blend.coeff_spec n L hl sym).1
  simp only [unpacked,price,len]
  refine sum_congr rfl fun d hd => ?_
  have lim := Nat.le_of_lt_succ (mem_range.mp hd)
  rw [min_eq_right (by omega : k+d+1 ≤ 29)]
  have hw (e : ℕ) (le : e ≤ d) :
      _root_.Alias29.Radix.unpack (Packed.base L) (Packed.packed L n) (Kernel.slot n d e) =
        Blend.coeff L d * d.choose e := by
    rw [unpackAt]
    exact wt d e (by omega) le
  rw [dot_eq A N G F ok fit k d i (J (k+d)) _ (Blend.coeff L d) (by omega) hw,Blend.weight]
  dsimp only [L]
  ac_rfl

#print axioms unpacked_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
