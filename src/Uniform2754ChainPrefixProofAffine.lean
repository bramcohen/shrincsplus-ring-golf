import Uniform2754ChainPrefixProofQuick
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)




def Line (f : ℕ → ℕ) := ∃ a b : ℕ, ∀ x, f x = a+b*x

theorem lineCenter : Line (cutCenter b c t) := by
  unfold Line
  refine ⟨cutSpan b c t 0 0 + cutSpan b c t 0 1 + cutSpan b c t 0 2 + cutSpan b c t 0 3,
    (2^0*spanCount b.val t 0 4)*2^(3-c),fun x => ?_⟩
  unfold cutCenter closeSpan
  simp only [mul_assoc]

theorem lineOff (i : Fin 4) : Line (fun r => shortOff b c t r i) := by
  by_cases h : i.val≤c
  · refine ⟨shortOff b c t 0 i, (2^(i.val+1)*spanCount b.val t (i.val+1) 4)*2^(3-c),fun x => ?_⟩
    simp only [shortOff,if_pos h]
    fin_cases i <;> simp [after,closeSpan] <;> ring
  exact ⟨0,0,fun x => by simp [shortOff,h]⟩

def endpoints (f : ℕ → ℕ) := (f 0,f 1-f 0)
def atRadix (r : ℕ) (p : ℕ × ℕ) := p.1+p.2*r

theorem Line.evaluate {f : ℕ → ℕ} (h : Line f) (r : ℕ) : atRadix r (endpoints f) = f r := by
  obtain ⟨a,q,h⟩ := h
  simp [atRadix,endpoints,h]

structure Seat where
  core : ℕ × ℕ
  offers : Fin 4 → ℕ × ℕ

def archive : Seat :=
  ⟨endpoints (cutCenter b c t),fun i => endpoints (fun r => shortOff b c t r i)⟩

def priceMask (d : Masks.Mask) (z : Seat) :=
  let off := fun i => atRadix R (z.offers i)
  let ask := fun i => if d i then 128*radix b.val*(16*radix b.val+off i) else 2
  (p true).descFactorial (roleCount d true) * (p false).descFactorial (roleCount d false) *
    ((off 2 + off 3)^(p true-roleCount d true) * (off 0 + off 1)^(p false-roleCount d false)) *
    (ask 0*(ask 1*(ask 2*ask 3)))

theorem priceMaskEq (d : Masks.Mask) :
    manual b c 0 p t R d = priceMask b p R d (archive b c t) := by
  have off (i : Fin 4) : atRadix R ((archive b c t).offers i) = shortOff b c t R i :=
    (lineOff b c t i).evaluate R
  simp only [manual,perBand,asked,priceMask,off,pow_zero,one_mul,if_true,Bool.false_eq_true,if_false]


def calcCol (z : Seat) (s : Masks.Mask) (m e : Masks.Mask) : ℤ :=
  let sign := sideWeight neg (signProduct (clipWord c e) s)
  if sign = 0 then 0 else
  let y : ℕ := sign * ((if flagWord m then 1 else 4) * priceMask b p R m z)
  (y:ℤ) * (PairLite.series (T*atRadix R z.core) L:ℤ)

theorem calcColEq (m e : Masks.Mask) (x y z w : ℕ) :
    seenCol b c p R T L neg m e x y z w =
      calcCol b c p R T L neg (archive b c (clipped b c ![x,y,z,w]))
        (markSlot b.val ![x,y,z,w]) m e := by
  have eq (a : Quad) : atRadix R (archive b c a).core = cutCenter b c a R :=
    (lineCenter b c a).evaluate R
  simp only [seenCol,colSum,costAt,priceMaskEq,calcCol,flagWord,eq]
  split_ifs <;> simp_all

#print axioms calcColEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

