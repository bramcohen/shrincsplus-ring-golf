import Alias29ContactsTarget
import Alias29Owners
import Uniform2752FinalPCstDefs
import Uniform2752FinalPFeeShare
import Uniform2752FinalPHfeeExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical BigOperators
noncomputable section
def sigma0 (i : ℕ) : ℚ :=
 if i = 0 then 0 else if i = 1 then 1 / 16 else 2 / (i : ℚ)
def chiQuota (q τ : ℕ) : ℚ :=
 (16 * (q : ℚ)) / ((q : ℚ) + 30 * (τ : ℚ))
abbrev Prefix4 (k : Fin 3) : Type := Fin (Event.width k) × Bits 4
def prefixCursor4 (k : Fin 3) (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : Cursor :=
 let v : Word44 := (⟨s₀.val, (lt_of_lt_of_le s₀.isLt ((Event.limits k).2.trans (by norm_num)))⟩,
  fun i => if h : i.val < 4 then b₄ ⟨i.val, h⟩ else false)
 (fromRoute v).cursor 4
def depth4Count (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : ℕ :=
 (paths (routeOf k ∘ a)).count (prefixCursor4 k s₀ b₄)
def tau4 (k : Fin 3) {q : ℕ} (a : Fin q → Core k) : ℕ :=
 ((univ : Finset (Prefix4 k)).filter fun p => 2 ≤ depth4Count k a p.1 p.2).card
def omega4 (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Bits 4) : ℚ :=
 let c := depth4Count k a s₀ b₄
 (c : ℚ) * sigma0 c
def prodSiteShare (k : Fin 3) {q : ℕ} (a : Fin q → Core k)
    (s₀ : Fin (Event.width k)) : ℚ :=
 (16 / ((q : ℚ) + 30 * (tau4 k a : ℚ))) * ∑ b₄ : Bits 4, omega4 k a s₀ b₄
def suffixEntries (k : Fin 3) {q : ℕ} (a : Fin q → Core k) (v : Word44) (j : ℕ) : ℕ :=
 ∑ b ∈ Finset.Ico j 11, ∑ d ∈ Finset.range 4,
   Short2755.Primary.RootGame.Alias29.added
    (paths (routeOf k ∘ a)).count
    Short2755.Primary.RootGame.Alias29.advance
    ((fromRoute v).cursor (4 * b + d))
def stageFactor (k : Fin 3) {q : ℕ} (a : Fin q → Core k) (v : Word44) (j : ℕ) : ℚ :=
 let p := routeOf k ∘ a
 if j = 0 then
  sigma0 ((paths p).count ((fromRoute v).cursor 4)) * chiQuota q (tau4 k a)
 else if j ≤ 3 then
  chiQuota q (tau4 k a)
 else 1
def rootHits (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℕ :=
 (univ.filter fun h : Fin q => ((drawAll k (Fin q) a).1 h).1 = s₀).card
def siteRawScore (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℚ :=
 (Load.unitCap k / (Fintype.card (Core k) : ℚ)) *
  ∑ z ∈ univ.filter (fun z : Core k => z.1 = s₀), atCore k a z
abbrev CProd (k : Fin 3) (q : ℕ) : Type :=
 Option (Fin (Event.width k) × Batch.Bucket q)
def rootFiber (k : Fin 3) (q k' : ℕ) : Finset (Fin (Event.width k) × Batch.Bucket q) :=
 univ.filter fun p => rootHits k p.1 p.2 = k'
def nuWtProd (k : Fin 3) (q k' : ℕ) : CProd k q → ℚ
 | none =>
    let F := rootFiber k q k'
    if F.card = 0 then 1
    else 1 - (∑ p ∈ F, prodSiteShare k (drawAll k (Fin q) p.2).1 p.1) / (F.card : ℚ)
 | some p =>
    let F := rootFiber k q k'
    if p ∈ F ∧ F.card ≠ 0 then
     prodSiteShare k (drawAll k (Fin q) p.2).1 p.1 / (F.card : ℚ)
    else 0
def ZProd (k : Fin 3) (q : ℕ) : CProd k q → ℚ
 | none => 0
 | some p =>
    let sh := prodSiteShare k (drawAll k (Fin q) p.2).1 p.1
    if sh = 0 then 0 else siteRawScore k p.1 p.2 / sh
end
end Short2755.Primary.RootGame.Alias29.Reentry
