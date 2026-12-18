import Uniform2754HighSourceOrbitFirstRoleTerminal
import Uniform2754HighSourceOrbitFirstRoleExtract
import Uniform2754HighSourceOrbitFirstRoleBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B a m : ℕ} {p : ℚ}

structure Chart (n : ℕ) (k : Fin 3) (a t B : ℕ) where
  H : Ticket → Prop
  A : Family n
  D : Fin n → Option Spot
  S : Finset (Fin n)
  v : Fin n → Role
  bs : List Bool
  target : Exposed k a H
  vis : ∀ i,Exposed k t (A i)
  clock : ∀ i,t+stamp D i≤46
  early : ∀ i,stamp D i≤11
  someRole : S.Nonempty
  valid : ∀ i∈S,allowed B (v i)
  len : B+bs.length=46

structure Scale where
  V : ℕ → ℕ → ℚ
  nn : ∀ r j,0 ≤ V r j
  gain : ∀ r j,2 ≤ r → r ≤ 73 → j ≤ 11 → ((2:ℚ)^j-1)^(r-1) ≤ (V r j)^r

def integerScale : Scale :=
  ⟨flat,fun r j => sub_nonneg.mpr (one_le_pow₀ (by norm_num)),
   fun r j h _ _ => flatOk j r h⟩

namespace Chart
variable (c : Chart n k a t B)

def row (f : FrameOf) (g : ℤ) (m : ℕ) :=
  event k B (fixed k a m B c.H c.bs)
    (joint k B false (held k f t g c.A c.D) c.S c.v)

def amount (f : FrameOf) (g : ℤ) (m : ℕ) (p : ℚ) (z : Scale) :=
    (probability c.H / 2^c.bs.length * price p B m) *
    (probability (history (held k f t g c.A c.D)) *
      (base t B ^ c.S.card / ∏ i∈c.S,(2:ℚ)^(c.v i).bits.length) *
       plain t B c.S (fun r i => z.V r (stamp c.D i)))

theorem onPath (z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B) (cut : t≤B) (l : B≤44) :
    avg (fun x => probability (c.row f g m x)) ≤ c.amount f g m p z := by
  refine select lo hi c.target path start stop l c.bs c.len c.someRole c.vis c.clock c.early
     cut c.v c.valid _ (fun r i => z.nn _ _) ?_
  intro U u i _
  exact z.gain _ _ (mem_filter.mp u).2
    ((card_le_univ U).trans ((Fintype.card_fin n).le.trans hi)) (c.early i)

theorem total (z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B) (cut : t≤B) (l : B≤44)
    (W : Finset (Chart n k a t B)) (P : Ticket → Bucket n → Prop)
    (cov : ∀ x b,P x b → ∃ c∈W,c.row f g m x b) :
    avg (fun x => probability (P x)) ≤ ∑ c∈W,c.amount f g m p z := by
  refine le_trans ?_ (sum_le_sum (s:=W) (fun c _ => c.onPath z lo hi path start stop cut l))
  rw [←averageSum]
  exact avgMono fun x => bucketUnion _ W (fun c => c.row f g m x) _
    (cov x) (fun _ _ => le_rfl)
#print axioms total
end Chart
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
