import Uniform2754RimArithmeticScaleGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

abbrev Cache := {T : Moments // T = guards}

private def basicCache : Cache :=
  ⟨fun u c h => if c+h ≤ 1 then guards u c h else fastGuardTable u c h,by
    funext u c h
    simp only [fastGuardTable_eq,ite_self]⟩

private def addEntry (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩

private def entry0002 : ℤ := 0x1a49d17c0e79e8f531b144f8de24d1a0eac9d298e8bcfc6e98d661d0370eab9215135c95c57fe03d075a49ef6dba244b75f3fca84ae854c77aaaa48778523cd7670000dff8ac413be9dd4515ca2d3a000000000000000000000000000000000000000
private theorem entry0002_checked : fastGuardTable (0,0) 0 2 = entry0002 := by decide +kernel

private def entry0011 : ℤ := 0x626e6d2a8fcc2ed8c105cf63b1a2acb9ee8a19932c8e79dd2ddd65b7e8c7406166b54ec363b2303eba5f81d5e7308861c997f9323afb1441918da82f62595fd9331fdf039ae45c705879e368c414e8400000000000000000000000000000000000000
private theorem entry0011_checked : fastGuardTable (0,0) 1 1 = entry0011 := by decide +kernel

private def entry0102 : ℤ := 0x0
private theorem entry0102_checked : fastGuardTable (0,1) 0 2 = entry0102 := by decide +kernel

private def entry0111 : ℤ := 0x4a94afca545d6cd5d115427c6ed06470558e5a2e0d9775c61e05dfd1ce8e416be2fbe5231f287a1474cd79d918933d60b562c45259c1e4ceb99a3c29804b24fca41a8b459eac4824c0ad8949da5275600000000000000000000000000000000000000
private theorem entry0111_checked : fastGuardTable (0,1) 1 1 = entry0111 := by decide +kernel

private def entry0202 : ℤ := 0x0
private theorem entry0202_checked : fastGuardTable (0,2) 0 2 = entry0202 := by decide +kernel

private def entry0211 : ℤ := 0x3d7aadab54bb30b88fb2893decdfae61a0be102de3a23d82b7833e932b7f69dc38fe127e5062dce2476a87d94fcf2d783aa95a956f9d83b5e047b16935aece8b4d23eb80dfa1856a5613d65a409205c00000000000000000000000000000000000000
private theorem entry0211_checked : fastGuardTable (0,2) 1 1 = entry0211 := by decide +kernel

private def entry1002 : ℤ := 0x0
private theorem entry1002_checked : fastGuardTable (1,0) 0 2 = entry1002 := by decide +kernel

private def entry1011 : ℤ := 0x4a94afca545d6cd5d115427c6ed06470558e5a2e0d9775c61e05dfd1ce8e416be2fbe5231f287a1474cd79d918933d60b562c45259c1e4ceb99a3c29804b24fca41a8b459eac4824c0ad8949da5275600000000000000000000000000000000000000
private theorem entry1011_checked : fastGuardTable (1,0) 1 1 = entry1011 := by decide +kernel

private def entry1102 : ℤ := 0x0
private theorem entry1102_checked : fastGuardTable (1,1) 0 2 = entry1102 := by decide +kernel

private def entry1111 : ℤ := 0x32baf26a18eeaad2e124b5952bfe1c26bc929ac8eea071af0e2e59ebb45542765f427b82da9ec3ea2f3b71dc49f5f25fa12d8f727888b55be1a6d0239e3cea2015153787a27433d928e12f2af09002800000000000000000000000000000000000000
private theorem entry1111_checked : fastGuardTable (1,1) 1 1 = entry1111 := by decide +kernel

private def entry1202 : ℤ := 0x0
private theorem entry1202_checked : fastGuardTable (1,2) 0 2 = entry1202 := by decide +kernel

private def entry1211 : ℤ := 0x25a0f04b194c6eb59fc1fc56aa0d661807c250c8c4ab396ba7abb8ad11466ae6b544a8de0bd926b801d87fdc8131e277267425b58e6454430854456353a093aebe1e97c2e369711ebe477c3b56cf92e00000000000000000000000000000000000000
private theorem entry1211_checked : fastGuardTable (1,2) 1 1 = entry1211 := by decide +kernel

private def entry2002 : ℤ := 0x0
private theorem entry2002_checked : fastGuardTable (2,0) 0 2 = entry2002 := by decide +kernel

private def entry2011 : ℤ := 0x3d7aadab54bb30b88fb2893decdfae61a0be102de3a23d82b7833e932b7f69dc38fe127e5062dce2476a87d94fcf2d783aa95a956f9d83b5e047b16935aece8b4d23eb80dfa1856a5613d65a409205c00000000000000000000000000000000000000
private theorem entry2011_checked : fastGuardTable (2,0) 1 1 = entry2011 := by decide +kernel

private def entry2102 : ℤ := 0x0
private theorem entry2102_checked : fastGuardTable (2,1) 0 2 = entry2102 := by decide +kernel

private def entry2111 : ℤ := 0x25a0f04b194c6eb59fc1fc56aa0d661807c250c8c4ab396ba7abb8ad11466ae6b544a8de0bd926b801d87fdc8131e277267425b58e6454430854456353a093aebe1e97c2e369711ebe477c3b56cf92e00000000000000000000000000000000000000
private theorem entry2111_checked : fastGuardTable (2,1) 1 1 = entry2111 := by decide +kernel

private def entry2202 : ℤ := 0x0
private theorem entry2202_checked : fastGuardTable (2,2) 0 2 = entry2202 := by decide +kernel

private def entry2211 : ℤ := 0x1886ee2c19aa32985e5f4318281cb00952f206c89ab601284129176e6e3793570b46d6393d138985d4758ddcb86dd28eabbabbf8a43ff32a2f01baa309043d3d6727f7fe245eae6453adc94bbd0f23400000000000000000000000000000000000000
private theorem entry2211_checked : fastGuardTable (2,2) 1 1 = entry2211 := by decide +kernel

def mixedCache : Cache :=
  (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry basicCache
    (0,0) 0 2 entry0002 entry0002_checked)
    (0,0) 1 1 entry0011 entry0011_checked)
    (0,1) 0 2 entry0102 entry0102_checked)
    (0,1) 1 1 entry0111 entry0111_checked)
    (0,2) 0 2 entry0202 entry0202_checked)
    (0,2) 1 1 entry0211 entry0211_checked)
    (1,0) 0 2 entry1002 entry1002_checked)
    (1,0) 1 1 entry1011 entry1011_checked)
    (1,1) 0 2 entry1102 entry1102_checked)
    (1,1) 1 1 entry1111 entry1111_checked)
    (1,2) 0 2 entry1202 entry1202_checked)
    (1,2) 1 1 entry1211 entry1211_checked)
    (2,0) 0 2 entry2002 entry2002_checked)
    (2,0) 1 1 entry2011 entry2011_checked)
    (2,1) 0 2 entry2102 entry2102_checked)
    (2,1) 1 1 entry2111 entry2111_checked)
    (2,2) 0 2 entry2202 entry2202_checked)
    (2,2) 1 1 entry2211 entry2211_checked)
#print axioms mixedCache
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
