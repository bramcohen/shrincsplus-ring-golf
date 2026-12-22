import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,27⟩
def factors := Factors.ofNum 4263 5128 4421

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨46,65538,0xd5d41a298d2d97000d5d4d88d0199b0a0000000000000000000d72f00f62d1e1d000d73195023214d620000000000000000000d7517e1819be68800d7654ded9684ab900d9109f054c7891200d508ec3cf02c04900d96be493564cc9c00d561c2f8a51562000d9e53d8f7b9993d00d5d55a42decfd3c00db42bc07ae5577700d73337d9c7b2aa300dba5a51fbd3d84900d7716deec29e3bb00dbc43efb239913800d30b844eceacce30000000000000000000d7203ad1db2a20300d720b1ff9ccacb30000000000000000000d774dbbdb0b788500d7781616bcee6b10000000000000000000d79dbdacf93880400d7b68b5fbfeeb7300d5745ec4d39647000d5467300d22ddfa00d5f0fe4f13f2fa000d5b3d181a76988f00d74b38bf69f217600d7210331b483eeb00d7b8017cf82f34e00d77a2275a3be83200d91d8a93188832600d7c5b97137a4b8300d91ede8fcbfa9b700d31f5c6d480006e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,65538,0xd737f895d400e0a000000000000000000000000000000000000d718c3f7717dfac000000000000000000000000000000000000d51aff6ba928a8e00db34c2f3c3d220700d71bdf6bb54f4b800db4ff0d52f33b0e00d732e8e3382945000db5fb02b68423b900d738ee090d4b61200db563f42fefd7e100d71d14fbe67441900db1049b974fdf3f00d545fc0b4d0382d00d7447ed1f0c023400cf8b69ead064780000000000000000000000000000000000000d7802409eb5e82b000000000000000000000000000000000000d75944abcae01d0000000000000000000000000000000000000d5585e81870802d00d7aaca6409baef500d75dd0f7136ddd700d7d0f91888dd99600d77a1f0ff132d4400d7e780c171d09da00d7815754ac9848800d7db814b25fe3fa00d75eac19df4e70a00d77993453d6e3e500d58e2fc763ab80b00d3ac7c4355ea75000cfd65099c780866⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,68808,0xd7c7b852a9466f200d7634236a3b7d3e00d7a8e33a820107000d745833f8172fec00d7720ddd1b574fe00d70cedb0b122cb900d7214bbabee2ae500d5777007573752600d55e0418ee53ff500d33ab6dea73139900d11f83a04ee160d00cba1da039ae6b82⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,75731,0xd508063fd91392900d50cc856940087c00d50fe85815260f200d312383305f7fe500d32cc39e4e1d78a00d33be38e326d59600cd0523d4a0d16ec00cf361113c513f3400cf977d1f4c545d000db116e6f84838d900d5cf1da3786c43700d9ca5a0a9f2acc100d57c7fde37123ae00d96055b096737ec00d5120961f9d8c1200d7daf2f426c25ac00d3457c8c422f62800d5da3c3b29ef89400cfd31ca32b9f31700cfc6391e7a1ea2c00c72fdc02974b8a300d5062c1e7e2e27d00d50aee35391b1d100d50e0e36ba40a4700d30fc1ff8d2c31a00d32a4d6ad551abd00d3396d5ab9a18c900cbf6e55d7cc7a6c00cf313880d3dd25800cf92a48c5b1d8f400d78017335e16db400d5cc3719dc34c6100d7431f8eb6c283700d57a1540ab8426a00d5f23399e1c411f00d5102f409ef356600d55144bc311373e00d3430658c96395d00d351d45f9214c8e00cfce44103a6863b00cd2e3a614dfc1f200c71ed2bbdc133f9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨507,80667,0xd1cc2160e440ba100d1d40d15d1ecd3c0000000000000000000cfba8cbeffbf0b900cfe23dc8f1755690000000000000000000c9a89e8f7d5d90c00cba53672add0e7100d91a11b787aa8d000d3d2b5fee5026d500d7baebc4a17ee4a00d36614556c3411100d73be3325405a4700d1d986f2b2d2ccd00d587d4949fdc85200cffc66a885637b500d35f468cf973b7500cd26ca81358940e00cbac1d3d915a22500c37cf8cc496f0fd0000000000000000000d1c4c327e9ab86e00d1cca3e5ffb28e30000000000000000000cfb0e402752756400cfd8628661601f70000000000000000000c984274e47bb37b00cb917cb3e5f385800d58df3a47b4bab000d3cc826f28e625b00d539c0175ca0e4e00d3611333f794aa100d3c0d242faf04c800d1d2164a982c34400d317a41277b612300cff26b567df44b800cff75a2e7d8177a00cd1c78b3d36afc500c92891940839a4f00c3383b4f18d23cb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨484,84206,0xcf686fd05aa8b2f000000000000000000000000000000000000cd4a384670fd7f3000000000000000000000000000000000000c7728b179d0e9f300d5f09873ee65cd500d1944068f0a461800d574af6fa0c517a00d12786af8ad3aa800d3f68a178ea255400cf6da2783a3598f00d321ee107df455f00cd63b99d67154e000cfd012a1cc1fc3200c943220bdf2c35600c90c4a08badb99400bf920012640fff7000000000000000000000000000000000000cf5debb2dd45585000000000000000000000000000000000000cd3cd874d6ea3c7000000000000000000000000000000000000c7453a95bee50fb00d35f55f8a7f350900d18b1abe1d0cfae00d308e6a643a333f00d1203e8a605172000d1665ebe7cb857a00cf630d5170a367500cf9fc692d6e038000cd5608c2e512c9400cd4eaafbb91679000c929ea47d45494100c57627f44583c5d00bf3e7f924676840⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,87285,0xd1142cefaaa948600cf2d87dd4e4bf4800cf90fe2abbd7f9600cda4cafcf2076f600cf01b46625769ae00cbe42f303365a6200cd1631c901d5b0200c99f90651f3d10b00c98c2a4a6bc83a200c507f1904b94a7a00c1b83ea616d8af700bb146b6520e47aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨285,90355,0xc91ae4202397c9f00c92375328fbb06a00c929158b60a766800c5706324e73df0700c5ab268f08e534d00c5cca21753b501f84bdbde9c4b9073e400bffbcb2153882b300c14f9a33b5853d000d10838669092d3f00cba21f229013ce900cf6d8d2b1046ff100cb171869bb06f0900cdb8399151a64e100c92cead7d9b539d00cbafd2b1d82de5d00c5e1e147391e44500c904e7084e0994300c1819b5b9c1f16300bfeaf740a77608000b7a1af193c736b000c91b97a8c384cee00c92428bb2fa80b900c929c91400946b600c571af25b8950d000c5ac728fda3c51600c5cdee18250c1e784bdc5c872519234e00bffe67cb203625800c150e8889bdc3a100cf51f100238bf5c00cba3002b8ab52a100cdd6668109b1f4500cb17b08b5e5dca800cd1caee7b1d8b6300c92d9e6079a23ec00cb1a0d34b04f81700c5e32d480a7560e00c75c702573b631500c182e9b0827613500bf44b0a8857691b00b7a5b7be96a369a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨378,92655,0xc55ac063f6c5af300c5648fbba0fc4370000000000000000000c1d81464581a54400c30e681082f73c20000000000000000000bb8849c163e3cf300bd66cbf033a9a1c00cd52b611800741400c909455e71bd40700cbc94a379fa10fe00c7595bdad07392500cb0d2210badb81600c56b636c00c5b1c00c9076561dc09aee00c3254a894903ba500c55a1816bf6de5400bdf2d850b849dfe00bd65927e310331f00b5245fbefea23c20000000000000000000c563ca0392b6efd00c56d9d8212f4cc40000000000000000000c1e82954ac09b0900c3167fd7a20bde00000000000000000000bba0385f1352c2100bd78459e13faf3c00cf7d618134682b000c90f5d6187b109300cf0172e890be8d000c7615986c072e9400cd2f099b5665a8600c57474068d21c9100cb2893e77001e7400c32d6ac256f45b000c785b19f9d0b7d600bf0248826f7e45600bf929e3296afd9000b51eecc0a5312b3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨801,93500,0xc1b1e58e94a3b3e000000000000000000000000000000000000bf41291646f1192000000000000000000000000000000000000b952e6fd4323e0c00c9a15fd3c28d52300c545a5fbcd7c79400c917bce86d74e6f00c3a56f427dfa8b800c7486354331f42500c1bb41b4839378f00c543a5c3fc756df00bf65d79579e33b700c1b27dca5f58f4a00bb17b2793fb0ea300b9c2b7afd5cba7800b135ace60adf279000000000000000000000000000000000000c1c98024748e059000000000000000000000000000000000000bf585d31707aea7000000000000000000000000000000000000b98855f37bbdfce00cbd5f4262fcf9fa00c5548d5cd933c0400cb3afa74b53ee1200c3b991a0fea1c0600c971c1d78e8ff2900c1d30264001092d00c76c6b65ed0339000bf7d7df74617cce00c3e93a231ddbe9900bb36a6545a9639600bbfb7f53bc7a8f600b1947ac3321c556⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨886,93720,0xc91ed0d779f90fe00c1aa7c3092b590200c77f84591fcd65e00c1149debe0f104800c5c04bd7da5de1f00bf244f95aeeb55d00c3b4388321c7a5500bbd34dfd5819fb400c118c23fdafdd2d00b7575b8ce63064100b91501157b857b000adbfa1911a8f779⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨532,98845,0xbb7f2608988dc6500bb8acf4d1fb10e400bb9277f08fe91f400b7eb69c614a8be900b9197edde54e61a00b92de33ce947cd900b16cd7a6513edf700b36ad07e691168b00b3d96fcfab3742000c3e781ad5e9108d00bf4e85e7ce6fda700c334fd6468fc64200bd995542e6eefde00c1567c8e45d1f6a00bb97afb5a39b70900bf3beeff79c548100b93ad3e5f55a3c900bb82fc34dab0fa900b50e91bc0d453aa00b3afc2cedc8cabb00ab4eff16ffd5ee7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99759,0xb7ec658d282430a00b7f9b4a13e5012e0000000000000000000b54eb14bcf792bd00b57a43d1ccbb7890000000000000000000af229906739266500b102283ba3e1b3000c139da3ccc774d900bba799d98d1d1c800bf8af59a5414c8100bb01ba24132a5f000bdb5aaad05c4ebf00b9017bec27b95c700bb9b5631e3c5f4b00b59739da88935a900b90e494704f645e00b162c2a5f95c86e00b122cbc1ed1d84000a7a3b615169788c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,99869,0xb5455ddc9a08278000000000000000000000000000000000000b1d99974fa4d801000000000000000000000000000000000000abf49cd00b6c40500bd94b969694318c00b90ee184e4c530400bbfd91e578a3c1700b74a3bcd409a7e200bb1b882e88ab98400b54be38f4ac4bca00b90c381b588ff4600b304f45c4e6acec00b5606a2b23624f700ad950822e4447fa00ad713a73e6e031900a3e3cc8e142f02a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,100175,0xbb08c582d47df5600b55ed1fc9535cc700b94bff332a2233300b3a99e4d35c817500b76e801999a9bc500b1a6acaa1908df100b5536e3be66e20200af3d5b15011de3f00b1a53f3942edce900a9a39a682360aef00a9b2608118affc1009ffcdf4803a82fd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,101369,0xadec900ab82bfcd00adfb84fa780012600af02abdb70ed02b00ab2ffc87951c4e500ab5cdcce69db7f500ab766eab6c8f02184a3a57fbb07ba80100a5aab330c2c048d00a7164ba8d2f3cdc00b75b46f032686ad00b1c51bc35b6888500b5ad278857abc3900b10e3ccfaa351d000b3cf575342dbea200af06047e5ba28fb00b19e986762bbf2600ab86a870947913200ade597c12a7436c00a73e0af2fb9912d00a7097b4e66de675009d8741b21f652e5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,102292,0xab3a97e76bb927c00ab43243ba68f4f80000000000000000000a79d4d814e22db200a7d39bf54b8f0e20000000000000000000a165ae9b7d237e100a3381ed1ef7979900b3bb1b33f521ae800af1de683c89c2f000b30fcfa97290ab200ad52f8c4d0f276e00b1251df7ff41de600ab491730706e17500af0b429ba2c667e00a7f7b6fc446848b00ab533bf8d7dc88a00a3a99d86d5a3d0400a37542c845d967b009b0580c10d6c7e7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,102373,0xa79ec32c1f6c95b000000000000000000000000000000000000a52658135c30b9c0000000000000000000000000000000000009f3b97976385cfe00b11bc4d321d01ef00ab6b95bfd10d2d900af5c81c0c5ac73200a9b034a08af740d00ad79fded99fbec300a7a71d4dc92331400ab5c6e79db0315900a5445a0947a7ea800a7bf7f63dcf07e1009ff3ae689d8ab69009fe740527478da40097367d7af40d24a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102508,0xad713f7bb2592d500a7d5024a5400c0300abc49d610291efe00a7162245328e66d00a9e8b848527e92200a50e50ac638accb00a7bbb96f803182000a18f48233b19c2100a5103a491846821009d0bcb380c7be8a009d23af81e89ae1f00933825ee2551a3a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103145,0xa1313eff3335df100a13a6752f5d015900a14083cf676b1b9009d722b5264892c6009da8a066eb2c803009dc769952ec63f90095668d4668c41fd0097e7dc2750a15170099413ba4e41d9b100a9ccb4cb02cb9aa00a52360333bfa14d00a917462a5d11f7f00a354ecd4e2c26f000a727f04e341765f00a1448fdca3b74de00a503f9d478e8a9a009ddac2858abcb1000a12a4795f1bcffd009972431612dabfc0097ab1e8e8065c79008b8ba3bc4c8b9d9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103780,0x9d61ab5bf8552f8009d6c0aa139f039d000000000000000000099b38ffdf96bc2f0099f4e6f6acbd9b9000000000000000000091420099d7ca9d800950177fbf6c263300a70b683a8bc31ed00a150fb059d5e4d600a54255a046a5560009f88386e2e6b23d00a3544f2faf9fcb9009d7327908bc529f00a12d5457790b041009b0fda9c1b1c80d009d662a6263d290b0095877b9e5ef558100911282c90e4860000850a4cba7ecba5e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104095,0x99990c67311543c00000000000000000000000000000000000097015ff432e5a380000000000000000000000000000000000008d452a3df6ef6f900a332b241c67f837009d81f8b5317d5d600a17033e2c22f1d4009bbf359a3536fd0009f820799c4f4c430099a274c146d2114009d500d232883ed1009723a41072564960099788cf3672047500912d89db48440b30087edbc5210d3fbc00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105081,0x9f58ecaafe89c050099b05fd2a1eb787009d98903c2c07a390097ec8c3b706a2cf009ba0ec6f615e3810095ba954a8d9c13e0099558f3cbbf2daa00930f87ce0081b640095417dddc9669ca008979e6a3540e2520000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107626,0x91768311888f26800918af99dd40c2ff0091968fb30c17f66008d186635c40b3e1008d74e9d488b31c3008da275b871a5a48007fd2f33e1afec1b00851d8144b4593a6008586d94289b2587009b706f979718e510095c934ca555d16f0099a6a36c4e96d370093f4940922d19e3009796128553e4f7400919e74ba65779d300952807d3fda477b008dbf3be0a00013c008f8a692f93c038c0085c52090465f3b20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111005,0x8d4bf5f0e2ec245008d5d80a7f97971a000000000000000000087c7a725651bffc008939669212c9ff500000000000000000007b5fba068507766008126675ec2a3d4900976800aaa87ac200091b8dc6acf8671300958ee4bfeee2ca2008fd00d517a7382800936e06ba4d62552008d69217146bc25e008fff5fbb596ef3d00896e17cbb23da0b008b6fb614e637f640081d340283c0cef80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113671,0x89242a3f700692000000000000000000000000000000000000083b3dc9b326d177000000000000000000000000000000000000776ab0860da22b9009347726565a82bd008d8cdf155578a51009161ef6bda04079008b969fbdb8460d2008f3b7a9b6e3abea00893109f2038e6a3008baf497b0d456e2008523f4282a30c95008748056e94de081007d5ff3f5f5ad4e80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115591,0x8f1bbc1d4767cf40089555d5da1d524a008d2d2605ccc8c26008756aa7659c2bb8008b05c7277c1e3880083f0032615c3b120087589322c848f2c007f9d8cba86434d10081f215b1bc665890073b1964748a31620000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 177993255043163711217691404029913512317751057170490557669146321199

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
