import Uniform2754ChainCompactFull
namespace Uniform2754.ChainCompact.Full
open Uniform2754.Small Selection ChainDetailed
open Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

theorem interpolate (c : Selection.Rates) (v : Selection.Prices) (ok : Valid c) {w m l u : ℕ}
    (hw : w ≤ m) (hm : m ≤ c.n)
    (lo : w=0 ∨ w < m → test c v 0 l = true)
    (up : 0<w → test c v m u = true) :
    Q c v w ≤ blend m w ((l:ℚ)/c.U) ((u:ℚ)/c.U) := by
  by_cases h : w=0
  · subst w
    have z := paid _ _ _ _ ok (lo (Or.inl rfl))
    by_cases y : m=0
    · simpa [blend,y] using z
    rw [blend,if_neg y,Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,mul_div_cancel_left₀]
    · exact z
    · exact_mod_cast y
  by_cases y : w=m
  · subst w
    rw [blend,if_neg h,Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,mul_div_cancel_left₀]
    · exact paid _ _ _ _ ok (up (by omega))
    · exact_mod_cast h
  refine blend_chord (f:=Q c v) ?_ hw hm (paid _ _ _ _ ok (lo (by omega)))
    (paid _ _ _ _ ok (up (by omega)))
  apply quote_convex ok.fit
  · positivity
  · intro; positivity
  · intros; unfold Mix.unitPrice; positivity

def accepts (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ)
    (high : Bool) :=
  test (rates q u b (A u b s.k) s) (prices blob p q u b s i)
    (if high then Page.span q b s else 0) (Page.lane p q b s high i)

theorem bound (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ)
    (hu : Width u) (hb : b < 11) (hs : Page.support p q b s)
    (check : ∀ high, Page.present p q b s high → accepts blob p q u b s i high = true) :
    Q (rates q u b (A u b s.k) s) (prices blob p q u b s i) s.w ≤ Page.price p q b s i := by
  have h := hs.2.2.2.2.2 (by omega)
  rw [Page.price,if_neg (by omega)]
  refine interpolate (rates q u b (A u b s.k) s) (prices blob p q u b s i) (rates_valid (A_pos u b s.k) hs.2.1 hu hb) (Page.supported _ _ _ _ hs) (l:=Page.lane p q b s false i) (u:=Page.lane p q b s true i) ?_ ?_ ?_
  · simp only [rates,Page.span,End.endWidth,End.used,Page.cap]
    split <;> omega
  · exact fun e => check false (h.1 e)
  · exact fun e => check true (h.2 e)

#print axioms bound
end Uniform2754.ChainCompact.Full
