import Uniform2754ChainRadiusProofJointUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

namespace Joint

theorem fixedSpan (b x Y Z y z : ℕ) (f : Flags)
    (cap : x+y+z ≤ b) (a : y ≤ Y) (c : z ≤ Z)
    (my : (f 2).toNat+(f 3).toNat ≤ y) (mz : (f 4).toNat+(f 5).toNat ≤ z) :
    span (coldGroups (upperCold b x Y Z f)) = b-x := by
  simp only [upperCold,span,coldGroups,coldCodes,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,groupOf,LatePair.decode]
  omega

theorem coverFit {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (hn : n ≤ 28)
    (decode : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq) :
    jointPack 29 1 ((coldGroups (upperProfile n d w E L (flags freq))).map (setLane 1)) < 2^128 := by
  apply safeLane
  · obtain ⟨a,b,c,e⟩ := sizes freq
    have total := P.count
    have age := P.hot
    have bound : w.x + tierSize freq 2 + tierSize freq 3 ≤ n-w.k-E-L := by omega
    have small : (flags freq 2).toNat + (flags freq 3).toNat ≤ tierSize freq 2 := by
      have p := congrFun decode (4,0,4,0)
      have q := congrFun decode (8,0,8,0)
      simp only [LatePair.decode] at p q
      omega
    have big : (flags freq 4).toNat + (flags freq 5).toNat ≤ tierSize freq 3 := by
      have p := congrFun decode (1,0,4,0)
      have q := congrFun decode (1,0,8,0)
      simp only [LatePair.decode] at p q
      omega
    rw [upperProfile,fixedSpan _ _ _ _ _ _ _ bound P.warm P.cold small big]
    omega
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact (show ∀ z ∈ coldCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz

abbrev Weights := Mask → ℕ → ℕ → ℕ → ℕ

structure Sheet (n u : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) where
  scale : ℕ
  radix : ℕ
  weights : Weights
  positive : 0 < scale
  radixPos : 0 < radix
  menus : Tables n d (n-w.k-E-L) w.x
  safe : ∀ l s μ,s+(n-w.k-E-L)+μ ≤ n →
    (∑ i ∈ range (29*(n-w.k-E-L)+1), weights l s μ i)*2^128 ≤ radix
  pay : ∀ l s μ,s+(n-w.k-E-L)+μ ≤ n → ∀ i ∈ range (29*(n-w.k-E-L)+1),
    coldWeights (n-w.k-E-L) w.x
      (hotGroups (upperProfile n d w E L f))
      (quietGroups (upperProfile n d w E L f))
      (sharedTable n u d l s μ (n-w.k-E-L) w.x (menus l s μ)) i * scale ≤
      (weights l s μ i:ℚ)

variable {u E L : ℕ} {w : Window} {f : Flags}

def ticketCeil (a : Sheet n u d w E L f) (l : Mask) (s μ : ℕ) :=
  (readPrice (n-w.k-E-L) (a.weights l s μ) (upperProfile n d w E L f) a.radix : ℚ) / a.scale

def boundQuote (a : Sheet n u d w E L f) (incoming : Bool) : Stack :=
  fun l _ s =>
    let k := (Partial.due incoming d l).card
    let b := n-w.k-E-L
    if s+b+k ≤ n ∧ k*2 ≤ E+L ∧ E+L < 26+k*2 then
      max 0 ((range (min k (n-s-b-k)+1)).sup' (by simp) (fun j => ticketCeil a l s (k+j)))
    else 0

theorem coverQuote {freq : Code → ℕ} (P : Possible n d w E L freq) (hn : n ≤ 28)
    (decode : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (a : Sheet n u d w E L (flags freq)) (incoming : Bool)
    (l : Mask) (z : ℕ) (s : ℕ) :
    tightQuote n u d freq incoming (E+L) l z s ≤ boundQuote a incoming l z s := by
  rw [exactly P hn u incoming a.menus]
  unfold fromTables boundQuote
  dsimp only
  split
  · rename_i h
    apply max_le_max le_rfl
    apply sup'_le
    intro j hj
    have b := mem_range.mp hj
    let μ := (Partial.due incoming d l).card+j
    have small : s+(n-w.k-E-L)+μ ≤ n := by unfold μ;omega
    apply le_trans _ (le_sup' (fun j => ticketCeil a l s ((Partial.due incoming d l).card+j)) hj)
    exact upperBound P hn decode _ _ _ a.positive a.radixPos _ (a.safe l s μ small)
      (a.pay l s μ small) (coverFit P hn decode)
  exact le_rfl

#print axioms coverQuote
end Joint

namespace Joint
open Paired.Duty

theorem boundedPanel [Fact _root_.Uniform2754.WarmReplay] {incoming first : Bool} {w : Window} {p : Paired.Pick (Fin n)}
    (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0)
    (a : Sheet n (Event.width i) d w (Paired.load p false) (Paired.load p true)
      (flags (pickFrequency d g p))) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first (boundQuote a incoming) := by
  apply radiusStackBound lim h hp
  intro m hm
  have le := coverQuote (possible h hp d) lim (actualDecode h hp d) a incoming m
  obtain ⟨hn,hp'⟩ := tightReceipt (i:=i) (p:=p) (d:=d) (incoming:=incoming)
    (first:=first) h.fit.ready m hm
  constructor
  · exact fun z s => (hn z s).trans (le z s)
  intro x l z y eq low
  exact (hp' x z y eq low).trans (le _ _)

#print axioms boundedPanel
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
