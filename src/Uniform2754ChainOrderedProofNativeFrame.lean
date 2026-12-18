import Uniform2754ChainOrderedProofNativePageLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000000

abbrev Fine := Bool × Window × ℕ
abbrev Pool := Bool × ℕ × ℕ × ℕ
def fineCheck (S : Sheet) (x : Fine) := S.kept x.1 x.2.1=x.2.2
def poolCheck (S : Sheet) (x : Pool) := S.other x.1 x.2.1 x.2.2.1=x.2.2.2

structure Frame {α : Type} (P : α → Prop) where
  values : List α
  proved : ∀ x ∈ values, P x

def concat {α : Type} {P : α → Prop} (L : List (Frame P)) := L.flatMap Frame.values

theorem concatOK {α : Type} {P : α → Prop} (L : List (Frame P)) :
    ∀ x ∈ concat L, P x := by
  intro x hx
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
  exact a.proved x ha

def good (S : Sheet) (k m v : ℕ)
    (h : ∀ x ∈ fineRows k m v, S.kept x.1 x.2.1=x.2.2) : Frame (fineCheck S) :=
  ⟨fineRows k m v,h⟩
def safe (S : Sheet) (k m v : ℕ)
    (h : ∀ x ∈ poolRows k m v, S.other x.1 x.2.1 x.2.2.1=x.2.2.2) : Frame (poolCheck S) :=
  ⟨poolRows k m v,h⟩
macro "lastFine " s:ident m:num k:num : term =>
  `(good $s $k $m (pageLiteral (block $s false $k $m)) (by decide +kernel))
macro "lastPool " s:ident m:num k:num : term =>
  `(safe $s $k $m (pageLiteral (block $s true $k $m)) (by decide +kernel))
#print axioms concatOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
