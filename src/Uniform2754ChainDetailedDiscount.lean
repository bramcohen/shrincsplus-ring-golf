import Uniform2754ChainDetailedDrop
import Uniform2754ChainCompactFull
namespace Uniform2754.Small.Packed
open Finset Alias29.Radix
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 50000
variable {n p q : ℕ} {a : Mass} {d : Denom} {T t : ℕ → ℕ}
theorem readRaw (good : block n p q a d T t = true) (k : ℕ) (hk : k ≤ n)
    (m : ℕ) (hm : m ≤ n-k) :
    radii n a d t k m = (raw a d t k m:ℚ)/U0 := by
  simp only [block,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,rowCheck,Bool.and_eq_true,
    decide_eq_true_eq] at good
  unfold radii read
  rw [if_pos hm,limb,←field,word,totalNeq]
  have h : ∀ j < n-k+1, raw a d t k (n-k-j) < R0 :=
    fun j _ => (good k hk).1 _ (Nat.sub_le _ _)
  rw [show (∑ i ∈ range (n-k+1),raw a d t k (n-k-i)*R0^i) =
      encode R0 (n-k+1) (fun i => raw a d t k (n-k-i)) from rfl,
      extract _ (by unfold R0; positivity) _ _ h _ (by omega),show n-k-(n-k-m)=m by omega]
end Uniform2754.Small.Packed
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Small.Packed

abbrev S := ChainCompact.Page.Store

def radiusAt (q u b k m : ℕ) :=
  Small.Packed.radius Series.low q (Series.bank q) u b k m

def config (q u b : ℕ) (s : Mix.State) := rates q u b (Full.A u b s.k) s

def spent (s : Mix.State) (l : ℕ) := 2*(s.x+s.y)+s.h-l

theorem radiusRead {q u b : ℕ} (hu : Width u) (hb : b < 11) (hq : 1 ≤ q) (cap : q ≤ 28)
    (k m : ℕ) (hk : k+m ≤ q) :
    radiusAt q u b k m = (Full.rad q u b k m:ℚ)/End.S :=
  readRaw (show block q (Small.Packed.num u b) (Small.Packed.den u b) (hist Series.low u b) (denominator u b)
    (Series.bank q u b) (Series.bank q u (b+1)) = true from Series.allIssued q hq cap u b hu hb)
    k (by omega) m (by omega)

theorem feeCost {q u b : ℕ} (hu : Width u) (hb : b < 11) (hq : 1 ≤ q) (cap : q ≤ 28)
    (s : Mix.State) (m e : ℕ) (hk : s.k+m ≤ q) (he : e ≤ 27) :
    (Full.fee q u b s.k m e:ℚ) / Selection.volume (config q u b s) =
    radiusAt q u b s.k m * (111/100)^e := by
  have hn : 0 < Full.N u b := by unfold Full.N alphabet;split_ifs <;> decide
  have hd : 0 < Full.D u b s.k 4 := by unfold Full.D;positivity
  have hf : 0 < End.F := by decide
  have hs : 0 < End.S := by decide
  rw [radiusRead hu hb hq cap _ _ hk]
  simp only [Full.fee,Selection.volume,config,rates,Full.A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (100:ℚ)^27=100^(27-e)*100^e by rw [←pow_add,Nat.sub_add_cancel he],div_pow]
  field_simp

def route (blob : Full.Blob) (p : S) (q u b : ℕ) (s : Mix.State) (i : ℕ) :=
  offers (config q u b s) (Full.prices blob p q u b s i)

theorem nextLoaded {q b : ℕ} (p : S)
    (x : Mix.State) (e : ChainCompact.Page.support p q (b+1) x) (u i : ℕ) :
    live p q u (b+1) x i ≤ ChainCompact.Page.price p q (b+1) x i := by
  rw [live,if_pos e]
  exact min_le_left .. 

#print axioms feeCost
end
end Uniform2754.ChainDetailed
