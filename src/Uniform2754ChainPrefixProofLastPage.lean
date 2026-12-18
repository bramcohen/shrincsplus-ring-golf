import Uniform2754ChainPrefixProofEndCharge
import Uniform2754ChainPrefixProofRewind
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


open Packed
variable {N : ℕ}

abbrev Library (N : ℕ) := ℕ → Bool → RateTable N

def Complete (N n : ℕ) (b : Fin 11) (c u : ℕ) (A : Library N) :=
  ∀ k i, k ≤ n → Represents N n b c u k i (A k i)

def page (b : Fin 11) (n u : ℕ) (A : Library N) (J : Window → TailTable)
    (F : ℕ → ℕ → TailTable) : Packed.Page where
  detailed := fun i _ w =>
    Packed.branch u b.val n w.k (detail u b.val n w)
      (contracted (J w) (A w.k i) w.k)
  pooled := fun i _ k r =>
    Packed.branch u b.val n k (Packed.pool u b.val n k r)
      (contracted (F k r) (A k i) k)

variable {A : Library N} {V : (Fin n → Status) → ℚ}
    {J : Window → TailTable} {F : ℕ → ℕ → TailTable} {D : ℕ}

theorem pricePage (hu : Width u) (hn : n ≤ N) (cert : Complete N n b c u A)
    (ok : ∀ w : Window, w.k+w.x+w.y+w.z ≤ n → Dominates b u w V (bill (J w) D))
    (F : ℕ → ℕ → TailTable) (i j : Bool) (h : Tracks b.val g w) :
    Native.last b c u V i j g ≤
      decode (Packed.scale u b.val n D) (page b n u A J F).detailed i j w := by
  have hw := h.size
  rw [Fintype.card_fin] at hw
  have hd := Packed.denPos hu b.val
  have len := fineSize u b.val n w hw
  rw [←detailEq u b.val n w hd,List.length_map] at len
  refine (Wide.finePrice hu (canonical N _) hn h (ok w hw) c i j).trans_eq ?_
  rw [←detailEq u b.val n w hd]
  exact endCharge (J w) D hn (cert w.k i (by omega)) _ hd (by omega)

theorem controlPage (hu : Width u) (hn : n ≤ N) (cert : Complete N n b c u A)
    (ok : ∀ w : Window, ∀ r, w.x+w.y+w.z ≤ r → w.k+r ≤ n →
      Dominates b u w V (bill (F w.k r) D))
    (J : Window → TailTable) :
    Coarse.Controls n b.val (Native.last b c u V)
      (unpackPool (Packed.scale u b.val n D) (page b n u A J F).pooled) := by
  intro i j g w r h lo hi
  have hw := h.size
  rw [Fintype.card_fin] at hw
  have hd := Packed.denPos hu b.val
  have len := coarseSize u b.val w.k r n (by omega)
  rw [←Packed.poolEq u b.val n w.k r hd,List.length_map] at len
  refine (Wide.coarsePrice hu (canonical N _) hn h (ok w r lo (by omega)) c i j r lo hi).trans_eq ?_
  rw [←Packed.poolEq u b.val n w.k r hd]
  exact endCharge (F w.k r) D hn (cert w.k i (by omega)) _ hd (by omega)

#print axioms pricePage
#print axioms controlPage
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
