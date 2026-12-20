import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,31⟩
def factors := Factors.ofNum 4285 5267 4462

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨58,65538,0xd5cea958bf73f1100d5cf67bc33e00aa0000000000000000000d72b2cd0b15c31400d72dc0dcb652ea60000000000000000000d74b9119063caa400d75f60ee8302ed400d90d897d040f2e000d505ef6895edcb600d967c2d47998bac00d55dc14c97d12b300d9dfa22560b301400d5cfe97211162dc00db3ecb9ee96906800d72f63b44bf0be800db9f92df7c3042700d76b80efaf1c7d700dbb8d1607e7b7d800d1bd1eef2dbf1810000000000000000000d7253c8c6f28c3c00d725b6f530cb2450000000000000000000d77af6eb05dea4700d77e47aa3a80a6a0000000000000000000d7a290f3a5836f100d7bc0ac3fae5a0700d57a22f3391f32300d54c3c1af26fff400d5f8ab3691d17dc00d5bb848f0cc314700d750445b31f58fc00d7260a5ab67d2b000d7be682c7d6967e00d780623fd23489d00d92105d942899f100d7cba22b7ccabf800d91ea131634027e00d1e7ce3e57f2072⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨75,65538,0xd72e45d43412679000000000000000000000000000000000000d70d8b980d5ada4000000000000000000000000000000000000d5020aa153ac9de00db2ceeca2b126fb00d71498f354e8b9800db46e745ff8630f00d72a80bcc44311700db553299f0b56aa00d72f38893b4c00f00db49ec08faa1cad00d711d025421b4b800db018f0943a698200d52c7845231d58100d70547e3193817900cf26d21da08249c000000000000000000000000000000000000d77f1de3e5a3f99000000000000000000000000000000000000d755383be5a5a5f000000000000000000000000000000000000d54359a735e541e00d7ab45a6d6bc89b00d75ed81d2f997e000d7d0c7a30445a3900d77a8ada3faa48300d7e5de0f4ea25d400d78055fc0dde5a800d7d6f56cbe9321100d75ab52238eadb900d76f0b88f2c493100d579e8834a3406500d36207bec1140ff00cf68d145d13efda⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨191,69073,0xd7bf559049e289000d75c8ecd4a5b18900d79edf50960207a00d73d688a4704fc600d7662801f19d16900d703480424e843e00d7138345fc03adc00d56194f92f5ce4700d5411d5c3237af800d313af46e06dcd900cfb0764dc25024500cb1c3b38f34c98e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨332,76309,0xd3e5d46d79e8cce00d3ef013693d5c4d00d3f507d40f96ca600d1e4bc8e97ae4f800d30b5e1c1a48ce700d3199ca5759108000cb86a896afa526d00cdfdcd3ef61838200cf543db31e08dbe00db041db423d614000d5b7566b101d6a600d9afec943a68b5d00d5651d50031f7ac00d94749d9e284b2900d3f922cd3f3ef3500d7af2947e52888900d322a69b8f9ff8b00d59bd3898c424bd00cf88784addb428300cf3d044aebba8c800c5ac0cf9a53897700d3e2fc2cc8273d000d3ec28f5e21434e00d3f22f935dd53a700d1e10b009f27a1400d30985551e0577500d317c3de794db0f00cb78d402813e19b00cdf6e2f4dee4b1800cf50c88e126f18a00d7777d4685fb6ea00d5b50ffa4818d3e00d738fae6b0a99e700d5633bea154aa1a00d5dbd0883a4b6bc00d3f64a8c8d7d63600d53af5c9b5f67f600d320cdd4935ca1900d32e375913a9eb900cf850325d21a64f00cbb3a4e689f8f3000c597a38ab28fe91⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨469,81454,0xd194af0a2b63f9000d19c0d1be844c690000000000000000000cf769c131e9c5c400cf9ab785e36efc50000000000000000000c9374f6fbe918df00cb4d80c7f3fb79300d901c36fcb6322d00d3a8e8f46367b7000d7901fd0041bdda00d341db2f089a91000d718c9e602c982800d1a125be4d95c3e00d554704e7fb4e8500cfb28ba0ea52f7700d32627cda24fd7800cbddd768c9aac8200cb2f678cc928da800c304c9f39fb157c0000000000000000000d18f49e7512134f00d1969f8d6eff2a40000000000000000000cf6fc0b5b740e4f00cf93b6415f5f3f40000000000000000000c91ef99912b1b1300cb404538e049ef200d575c62a7ba4d1c00d3a43a3bbad9c0e00d523612d027401800d33e1f19e0a11fb00d39a36ceb308ee400d19bb27338173b800d1f3d116708cb0100cfab724f2706b9100cfb1e76659f558900cbcff4fe22e59f500c7b0dd6c38646e800c1b6f9e62fa8da4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨474,85027,0xcf30c06c97adecb000000000000000000000000000000000000cd0de9f0e2653d8000000000000000000000000000000000000c709d97d01971d200d5b37be46b1cfab00d161207a17125d400d5431ff97489eb200cffddbf8874c85400d3ad049b618914700cf356721fcae40f00d1e4adf7253b07d00cd24677a5778a3500cf7680a867ef3a500c7efda84ff79aa600c7704c61ff2ebfa00bf06ecd15e28d34000000000000000000000000000000000000cf2967e17885c95000000000000000000000000000000000000cd04da533c6cead000000000000000000000000000000000000c5d991c618a7a5400d33cac92c324f1c00d15a8408b53020700d1d837b7e4f43ab00cff3798430a542900d13a8e0b37194b900cf2e02097b9621c00cf656953f198c6100cd1b1d9af83634f00cd15f8899a9d17200c7cf4b1d70a93f500c50954ee8f4bce800bdacf945b1f0400⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,88070,0xcfdedd89dbc3efc00cdfe14ca4068a0a00cf57eabc882895800cd5fe022ca79c1900cdb359e2b23c08100cb8d9ca9d0cd2b700cbcba893ff02bc800c94ad56268541eb00c939d0c98c5a21c00c3795eba22865c700c12748d4a2176e600b95575349e6a903⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨312,91172,0xc7bda8d12ea293900c7cbbab776849d300c7d4f8575bbae1000c514a0beee233f100c54368eaacd7ff400c55e10c685c095372bd2213965474b4f00bf5eb7bf4a41c5500bfd3890b2ec930b00cfb0d98fa360b9200cb5538327d2b8f000cf283ff6fe82b1c00c9c207be003895900cd5f2501f6f742900c7db440682d406500cb4fe4ec3452f2a00c56efaf399ded8100c77f91f62f0939c00c10d83aac09fd0700bf33e605633edd600b5ebbd04e00664900c7bec201c4f2d3a00c7ccd3e80cd4dd400c7d61187f20b21000c5159dc008f291800c54465ebc7a751b00c55f0dc7a08fe7a72bd27adc833c626c00bf608c56473ca3100bfd55da22bc40e700cf1929ff0bb7f4600cb55ecb093aeb7500cd834d475d9f1e900c9c2f98a056417300cbcd83f6d19051a00c7dc5d37192446500c9be379e132ed8600c56ff7f4b4ae2a700c705529dd72b0e100c10e6df63f1d3f500bd9e8d10e7e313d00b5f0bb44a3eca0b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,93589,0xc505abf37dded6f00c50d82241aef1fe0000000000000000000c151cfc21dd390600c187322d3f025ee0000000000000000000b9f621f4e27c68f00bbdd12666d4615600cd0b4556308872800c7a0e348e0cb06800cb648360e6070d800c70ba4757502f6500c99c14b2bcab65c00c512f71b1ecf45800c7884ba8c30f93200c1aac94e35af1f100c3e9eaef0fb7a1b00bd517e71dac126c00bbb694542b8b95400b34f396525bbe0e0000000000000000000c50bea34df749ea00c513c3a5ce374a30000000000000000000c15ca7aa9b70cf600c1921e5e4e96d0e0000000000000000000bb0b898afccca5400bbf37983c4ffa9b00cf3179c77a8873b00c7a982beb5268c900cd97798887e89fe00c7113eb486eda5f00cbd6fc48295385d00c5193ad3dfc62df00c9c05f396ab195200c1b5c25e4a1620000c717f96e15ef64d00bd5cde2b32bdefd00bdf5459813a511300b34e1fe75032760⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94562,0xc139ad033688f47000000000000000000000000000000000000bdba441ea4c9448000000000000000000000000000000000000b7a2606cd9221db00c93c374d591eaff00c3eb1c10b964fed00c7a23e5af4daade00c338f7b098ee0ab00c5e174eb0a31cb400c140e95828b10ba00c3cd66dcbef72f200bdf1c76a5ff16fd00c127bc62c4cb36600b96859d17dfa3cf00b9047bd302d2bb500af55c5716bad047000000000000000000000000000000000000c1492c5a6bed1c6000000000000000000000000000000000000bdd7c2f4791b3ef000000000000000000000000000000000000b7e34e9ee27665d00cb696ad50f93ead00c3ff56722ae1d8700c9de0774c54acff00c3467665846917c00c913239cc1976cc00c150832827747ef00c707ada46e71aa500bf07f104370938a00c3520278831ca2a00b98db704b7eeaf400bb29b7e634820ad00afbc3b8ec2b192a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨919,94847,0xc7a68e72142b75b00c131cfd3e43f4d100c716965277f605000bf8650d9ebb707300c53f26b43d689fd00bd918a273c21fb500c32dca09c8778f000bb32e2179a427b200bf7238af4ae88a700b5993074e73c3ed00b736d8b5ddfd6a100abc8f2c5786201f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨524,100456,0xb9f9852f8e6fb1000bb04e4e48054d8f00bb0a3c7ccaa5a2600b7321d6f3d5e95e00b7619b7783217fe00b77caaf2a23ee8a72af9778842068f1600b19ebdd1154531100b311a078655a6a000c3574ad5c84136200bdd2ddebc98df4000c1ab2c6dfbb72ae00bd17c8efbd7202e00bfcd75edeccaf8d00bb0de0387ff02f400bd9aa613421fda500b78dd6e0f8288b400b9d88e92cccb1ff00b33a2d165d6651900b1d1a066437dd4d00a94aa6cda86592c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨311,101357,0xb734b7682fcb69c00b73daa1dbd52d8f0000000000000000000b38c7e610829be400b3c4b74b7452c910000000000000000000ad352a23e925d7700af1b36d4659f76000bfa351d57bf7d7b00bb187ff47eaf84b00bf0317831b053e300b94e799efef47da00bd18035b5dd601300b743e5a24ff4a2b00b9fcd596f56880900b3ea2218fa28a0200b73cf1386e1f4bc00af8d0f85b7f476b00af28298fd291ebf00a58dbc0c1e5a594⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨366,101417,0xb384cb697cda71e000000000000000000000000000000000000b10d119c4bbdea9000000000000000000000000000000000000a9fcee5bc4a266f00bd0078bcb532c4a00b7547a36a2f5b5e00bb3d4f5658df1ab00b5971835879944000b958d2c06757a3300b38d3682a2a124b00b73c23c3ab1170900b12b562d6e3d6fd00b38bd721eab507700abacbcefdc4e0fe00ab5d4f575749a5900a1aee3614cb643b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨449,101650,0xb93e8519d90294400b3a2bdbf28fbf6300b788c76619a8dd800b1f2b02f9cd6b6500b5a7cc076ec9ca500afe1235ca4d1efd00b37c67b4da0afb700ad58e573afe230600afc010a06c476b200a79a69b086987f600a7804e96c62c652009d9ca863ff6beec⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102853,0xad086a1a2402be500ad10ed6067c7ba800ad1684a966bf4ff00a933a3eb52367ff00a96469297a0d8a000a980331541767e172a16ce6abbce09a100a387d1090683f6900a5036e6e853faa400b58c68166aa7f6d00b10085165455d9600b3e1a0568bbea9200af2c348782092a800b1fb9fa656fcef900ad1a53c96573d0500afb6bc594dead7000a991d5527c5f0c600abe1ac68acba10b00a52a4edbc5cd26100a3b83940f7f186e009b26ce7345f3b5a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,103856,0xa93f433f7c5f24700a9489ff205dec7d0000000000000000000a589a3f6b5d3ff200a5c2d67570b933400000000000000000009f2b3fbace1c61f00a10e0179f49336000b1df714924c69c000ad32b8b9fa46aed00b120eb389dd9bab00ab6475a2832256600af2fcd411b0549700a94f254be0e9a2000ad0b55f929cc92d00a5e8eba0a18ea2f00a93f8bc34048ce700a17a9b9d1f6e79f00a125d3630adb3b5009777fcb5b4a2e3b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨340,104013,0xa58df39b488a469000000000000000000000000000000000000a30a068015836e80000000000000000000000000000000000009bf0bc4df12ba7c00af224919ff88ef200a970bdcb7da598f00ad5df8ec651e42500a7ad55c93f7c67100ab71db552371ea700a596b357f3f2d7100a948f6a96ed468700a32892149aa833f00a58e8f02e42570d009d9c6590ea48c27009d5fde770ef78f20093a069b16bde5a7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104203,0xab64b5a6be2733b00a5c1172fbeca8d500a9acfdd10ca640000a504b1f6187f8ce00a7c2f7178a482ff00a1e9ae2f013e32200a58a35bf816da44009f559d47c355aa600a1c53473e447dc800999389ca8237b89009987357bc3e122a008f9b2bbb826d2ad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,105262,0x9f0d4fbff96c4ab009f15f9b74356ec6009f1baa699870fec009b346593703d0f9009b64b40363fc596009b803a3d9240cf27293712992b156a29009586f607f95dd2a009701f088ff470dc00a7b898cb3cc73f600a3117670d3b051c00a70593a6801ea1d00a138bcf003824f300a50d78d80ea78f1009f1f8ad9a1f0b9c00a1c80faf2a9d440009b91b1860f4eeb5009dede1286769cbf0097282a41130d25f0095cb2cdb8443f9b008d2a5f3b618a242⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,106055,0x9b472f36f33d04a009b50b7a9b6d2f870000000000000000000978ed1080eef32b0097c7c3ccc52352c00000000000000000009133885d325cc43009310f4e79aa55f700a509c6edf3eebed009f46ab55ca22bf100a339d3e5273b5c4009d7407d01cf74c200a1439fdd79e9c80009b575b7817a8a83009f17ea4e9fd8e140097edac2d084cf44009b4ab1d2510b72800937c4710467186e009336a512703823f0089826dff4f36ecc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨312,106009,0x979b2825aa0a2e7000000000000000000000000000000000000951016cb42efa320000000000000000000000000000000000008f017d7ee2ea77900a14282e717a0ff3009b8a1ab3eb6e49c009f7db6286a79acb0099c2a26d943ce01009d8c8717be2c8950097a41936d60cdef009b5b6f59d1847c000952ead3406364a40097a0ba5cf8cea6b008fa4f4ca30b8779008f78eae9e5ed57b0085b2ac770529fad⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106053,0x9d8e3d4e772c9600097e2ea51c78676f009bd6d888d46d100009713b5ddb72be0d0099e74dba1e57cb50093fe8ee8a145d3a0097a46506017f024009160e3a089d37460093dfdad92e63216008ba4d405e8cfac0008ba7d3663e65c4500819336695223f75⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106701,0x911e8c1ddce8f06009127320aff4f5f700912cf7818e0c635008d4d297e3057920008d7d4ac1b16b110008d988038ba8a2780085887beba46dde50087b6b4d0ea45a8b00891817b30046adf0099e850bc642abff009527587bef583cd00991e2f0b438fbdb00934d90326ffc3e8009723e30221f3d3a009130c9edad29eb70093eab58a5f99c0d008da999ad7c81e0f00910b389e757f82400893e9dc40477f540087c94019a66aa23007f2978cbb426fab⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106930,0x8d5212ce214d01e008d5bd488b3e90b80000000000000000000899995df59980320089d3ca884639700000000000000000000081de67b822cd44400850a8e8c7ce87d000971bee29c427dce00915696ad76679fd00954c18d45072dbc008f8295f503bcf6b009353c687094d66e008d6285a958ef9d5009123b1509d0163b0089f9e93330d7c2b008d54f967ac2d708008578ded520b9340008394f21be86b9e000770eb530e3a6e5f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106710,0x8988cb1787cf56f00000000000000000000000000000000000085f14d4ebe922bb0000000000000000000000000000000000007f064a2792bed0e00934077c913063ae008d828b920fc82b5009177bd44573fa2f008bb599140bff7dc008f81ac12c7008fb008991b8fa5c74b08008d4b6489e7b49bd008717b160d63d3d5008978afe119cceca00814397c7f61b058007b94a22f1cb4673006f62623c9b846de⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107042,0x8f686c7d47170720089b2257052cafe6008da3d9a4501682d0087e717c046b476a008ba7aa0f6822b4a0085b30367f37a2f200895bbc4460d82ea00831141368529f150085573bb238feda5007b33f837f453d84007356259bf3e8fc700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108980,0x8181f81830bf9d8008196150b17620a00081a178651559c19007d3cc98aae72828007d99e38e448e9ea007dc7b97cda3795f00717c8a4405ad2360075d157e7ad58ab300773e85768a008a6008b87a8a93f184380085d438b3f6934700089bcee7519991500083fd0447ad447360087ab63bb2df47850081a93adb33188bc00853ebb56f190522007de4ae6baf0c5fd007fe77bfbf8ded68007771466d24fcff50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111692,0x7d6cecf42f076d7007d7ea236cf433d500000000000000000007922fe038c1e51200797c00f24ecf3f700000000000000000006d1ea3915e240ac0071dfd8f95396d1b00878be5bf2b0f5260081d45bfe5bcb6e30085b5b17a76f01f2007fede6a2d77aa2800839652d581fd00f007d8a616939ea592008127b055932078a0079b2dbd89a5afe4007bec55063713c5d00737cc8f2740f8b30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113620,0x795a8238560fb3a000000000000000000000000000000000000752f6c83719e8af000000000000000000000000000000000000692792b7c81eb7a00837af34a8786c17007dbd03e255d417800819bcf73e67e9a7007bccdbb74392a16007f77713b8498e7a00796808e78e26d16007d0eab9efadd41300757f45febd23b180077d44415cee57fe006f1ed2c838526b20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114916,0x7f5ec9c5bd80f27007999eb2261fb1f2007d78705932cbe860077a28497eb2abba007b50de208b4ee4500753e10121da96d80077d50476f0232fd00712d2625e3f7f76007372aff920badd100656159d2fa3b50e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 84296231648967032643267470847680950083310366991676314967242414

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
