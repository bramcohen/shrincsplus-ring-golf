import Alias29Alphabet
import Mathlib.Logic.Equiv.Fin.Basic
namespace Alias29.Alphabet
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def takeLow (r n : ℕ) : Fin (n*r) ≃ Fin r × Fin n :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def unpack11 := Equiv.refl (Fin 255)
def unpack10 := (takeLow 2025 255).trans (Equiv.prodCongr (Equiv.refl _) unpack11)
def unpack9 := (takeLow 2025 516375).trans (Equiv.prodCongr (Equiv.refl _) unpack10)
def unpack8 := (takeLow 2025 1045659375).trans (Equiv.prodCongr (Equiv.refl _) unpack9)
def unpack7 := (takeLow 1445 2117460234375).trans (Equiv.prodCongr (Equiv.refl _) unpack8)
def unpack6 := (takeLow 1445 3059730038671875).trans (Equiv.prodCongr (Equiv.refl _) unpack7)
def unpack5 := (takeLow 1445 4421309905880859375).trans (Equiv.prodCongr (Equiv.refl _) unpack6)
def unpack4 := (takeLow 1445 6388792813997841796875).trans (Equiv.prodCongr (Equiv.refl _) unpack5)
def unpack3 := (takeLow 1445 9231805616226881396484375).trans (Equiv.prodCongr (Equiv.refl _) unpack4)
def unpack2 := (takeLow 1445 13339959115447843617919921875).trans (Equiv.prodCongr (Equiv.refl _) unpack3)
def unpack1 := (takeLow 255 19276240921822134027894287109375).trans (Equiv.prodCongr (Equiv.refl _) unpack2)
def unpack0 := (takeLow 255 4915441435064644177113043212890625).trans (Equiv.prodCongr (Equiv.refl _) unpack1)
abbrev Symbols := Fin 255 × Fin 255 × Fin 1445 × Fin 1445 × Fin 1445 × Fin 1445 × Fin 1445 × Fin 1445 × Fin 2025 × Fin 2025 × Fin 2025 × Fin 255
def decode : Fin (255^15) ≃ Symbols := unpack0
theorem positions (x : Fin (255^15)) :
    let u := decode x
    u.1.val = x.val%255 ∧
    u.2.1.val = x.val/255%255 ∧
    u.2.2.1.val = x.val/255/255%1445 ∧
    u.2.2.2.1.val = x.val/255/255/1445%1445 ∧
    u.2.2.2.2.1.val = x.val/255/255/1445/1445%1445 ∧
    u.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445%1445 ∧
    u.2.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445/1445%1445 ∧
    u.2.2.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445/1445/1445%1445 ∧
    u.2.2.2.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445/1445/1445/1445%2025 ∧
    u.2.2.2.2.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445/1445/1445/1445/2025%2025 ∧
    u.2.2.2.2.2.2.2.2.2.2.1.val = x.val/255/255/1445/1445/1445/1445/1445/1445/2025/2025%2025 ∧
    u.2.2.2.2.2.2.2.2.2.2.2.val = x.val/255/255/1445/1445/1445/1445/1445/1445/2025/2025/2025 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def digitSum (x : ℕ) := digit x 0+digit x 1+digit x 2+digit x 3
def sumOf (u : Symbols) :=
  digitSum (word top u.1) +
  digitSum (word second u.2.1) +
  digitSum (word middle u.2.2.1) +
  digitSum (word middle u.2.2.2.1) +
  digitSum (word middle u.2.2.2.2.1) +
  digitSum (word middle u.2.2.2.2.2.1) +
  digitSum (word middle u.2.2.2.2.2.2.1) +
  digitSum (word middle u.2.2.2.2.2.2.2.1) +
  digitSum (word last u.2.2.2.2.2.2.2.2.1) +
  digitSum (word last u.2.2.2.2.2.2.2.2.2.1) +
  digitSum (word last u.2.2.2.2.2.2.2.2.2.2.1) +
  digit (word guard u.2.2.2.2.2.2.2.2.2.2.2) 0 + digit (word guard u.2.2.2.2.2.2.2.2.2.2.2) 1 + word guard u.2.2.2.2.2.2.2.2.2.2.2/256
theorem sum147 (u : Symbols) : sumOf u = 147 := by
  have h0 := (topOK _ u.1.isLt).2.2.2.2
  have h1 := (secondOK _ u.2.1.isLt).2.2.2.2
  have h2 := (middleOK _ u.2.2.1.isLt).2.2.2.2
  have h3 := (middleOK _ u.2.2.2.1.isLt).2.2.2.2
  have h4 := (middleOK _ u.2.2.2.2.1.isLt).2.2.2.2
  have h5 := (middleOK _ u.2.2.2.2.2.1.isLt).2.2.2.2
  have h6 := (middleOK _ u.2.2.2.2.2.2.1.isLt).2.2.2.2
  have h7 := (middleOK _ u.2.2.2.2.2.2.2.1.isLt).2.2.2.2
  have h8 := (lastOK _ u.2.2.2.2.2.2.2.2.1.isLt).2.2.2.2
  have h9 := (lastOK _ u.2.2.2.2.2.2.2.2.2.1.isLt).2.2.2.2
  have h10 := (lastOK _ u.2.2.2.2.2.2.2.2.2.2.1.isLt).2.2.2.2
  have h11 := (guardOK _ u.2.2.2.2.2.2.2.2.2.2.2.isLt).2.2.2
  unfold sumOf digitSum
  omega
#print axioms positions
#print axioms sum147
end Alias29.Alphabet

-- rss41002
