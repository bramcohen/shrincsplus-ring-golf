import LateDirectRateBound
import Uniform2754LateProductRateBoxEq
import Uniform2754LateProductRateFoldRead
import Uniform2754LateProductRateRadix

namespace Uniform2754.LateProduct.Fast.Direct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.RapidRank Paired.Forest.Single.Prefix
open Alias29 Finset Fold
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

theorem box_matrix {u b e l : ℕ} {i o : Bool} (h : e+l ≤ 28) (tag : Fin 3) :
    Box.eval u b e l i o tag.val = Raw.matrix u b e l R B (28-(e+l)) i o tag.val := by
  rw [Box.eval_eq, Fold.eval_raw, matrix_poly u b e l (28-e) i o tag,
    matrix_poly u b e l (28-(e+l)) i o tag, show 28-e+1 = (28-(e+l)+1)+l by omega]
  apply Fold.cut
  apply polyBound
  intro k hk
  rw [← Mixed.Kernel.channelPoly]
  have small := DirectBand.channel_lt (u := u) (b := b) (e := e) (l := l) (k := k)
    (by omega) i o tag
  rw [← Mixed.Kernel.channelPoly] at small
  apply (polyDigits _ R _ small).trans_le
  exact Nat.pow_le_pow_right (by unfold R; positivity) (by
    simp only [populationSize, lanes, if_true, Bool.false_eq_true, if_false]
    omega)

def rate (u b k e l : ℕ) (i o : Bool) (t s : ℕ) :=
  Raw.readRate (R, Box.eval u b e l i o t) k s

theorem rate_eq {u b k e l s : ℕ} {i o : Bool} (tag : Fin 3)
    (h : k+e+l ≤ 28) (hs : s ≤ k+e+l) :
    rate u b k e l i o tag.val s = K u b k e l i o tag.val s := by
  rw [rate, box_matrix (by omega) tag]
  exact read_fixed (t := tag) h hs fun j hj =>
    DirectBand.channel_lt (show j+e+l ≤ 28 by omega) i o _

open Mixed.Kernel

theorem rate_fetch {u b k e l s : ℕ} {i o : Bool} (tag : Fin 3)
    (h : k+e+l ≤ 28) (hs : s ≤ k+e+l) :
    rate u b k e l i o tag.val s = fetch u b e l (28-(e+l)) i o tag k s := by
  have same : Raw.matrix = Mixed.Kernel.matrix := by
    have q : Raw.quoted = Mixed.Kernel.quoted := by rfl
    funext u b e l R T L i o t
    simp only [Raw.matrix,Mixed.Kernel.matrix,q]
  rw [rate_eq tag h hs]
  simp only [K,Raw.readRate,rates,same,fetch,slab,radixFor,unpackAt,
    show 28-(e+l)+e+l+1 = 29 by omega]

noncomputable def deck (u b : ℕ) : Deck := fun e l i o t =>
  let a : Fin 3 := ⟨t%3, by omega⟩
  (radixFor u b e l (28-(e+l)) i o a, slab u b e l (28-(e+l)) i o a)

theorem agrees (u b : ℕ) : Agrees (deck u b) 28 u b := by
  intro e l _ i o t
  have et : (⟨t.val%3,by omega⟩ : Fin 3) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  simp only [deck, et]

theorem packet (u b bits k e l : ℕ) (i : Bool) (G : Gain) (h : k+e+l ≤ 28) :
    applyPacked (deck u b) bits 28 k (e+l) i G e =
      ∑ s ∈ range (k+e+l+1), ∑ a : Fin 3, ∑ o : Bool, rate u b k e l i o a.val s * G o a.val s := by
  rw [byPacket (agrees u b) bits k e l i G h, applyRow]
  refine sum_congr rfl fun s hs => sum_congr rfl fun a _ => sum_congr rfl fun o _ => ?_
  rw [rate_fetch a h (Nat.le_of_lt_succ (mem_range.mp hs))]

end Uniform2754.LateProduct.Fast.Direct
