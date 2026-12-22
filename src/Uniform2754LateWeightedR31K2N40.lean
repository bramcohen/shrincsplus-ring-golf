import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,31⟩
def factors := Factors.ofNum 5109 9152 5740

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d51f6ed0d9a1c7600d51f6ed0d9a1c7600d51f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨396,65538,0xd5c4c3d068b04a400d5c58233dd1c63d0000000000000000000d72447e5fad9d7c00d726dbf1ffd090e0000000000000000000d7411d132936ba800d754ece8a5fcfd900d907d8ce72128a900d50073a1ebf8f5400d9602a24c1ce28700d5566d7a1068a2200d9d561a2e1d853300d5c603e9ba5287000db37ab2dbd57e7100d7287ec9956e65000db94d3632a0b82a00d7610ce9d2168db00dba5540fc4c0c1e00d123e7572f2fe940000000000000000000d7f4e13754cdf7e00d7f5b5ea70debc80000000000000000000d94325d320e1cc700d94607388e6d6f50000000000000000000d9621cbf0ba60ad00d9783eef8d0b89c00d7419756a688ae400d71bdfcb27ec41800d7ad3370531caa500d77af2cce523b1800d91de746619219700d7f646d39e0137c00d97b27bc5db6fda00d947db256793c2400d9e91c3df6f0c5500d985cab0dc5018c00d9da4c5452f281800d313704c71b66f6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨513,65538,0xd71d70ba0c07334000000000000000000000000000000000000d5f4d093aca5311000000000000000000000000000000000000d3b18133621e28f00db1f06aabb3cd0800d707b9405b647d000db36f8506b76db200d71bbe4c3980f5c00db42e684d57627200d71e5e71c7ef7a600db34c47e2e7f4e900d5fd2cc95457cf600d9d1d2c0cc6ac6f00d502320359b97d000d541075379f4dbe00cd2e43ca85532f3000000000000000000000000000000000000d93bbdeb4dfb390000000000000000000000000000000000000d914b6d6aba892c000000000000000000000000000000000000d5daf4a8a57e37d00d96219e087a5a2300d923edcfba8201500d98031cef2b92a500d93a032aeb703eb00d98f9c606d6082500d93cc77e91e8b8700d97f27cd027ae2b00d9196258a45559300d920ae99638c8d200d71bc7085d2d7cc00d3792a7f96f89eb00cf43504cad85f59⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨454,69537,0xd967686224b3c7d00d917c4c2db5a20900d94a4f0767e05da00d7f81947be20dae00d918cb46980299600d793a727538387800d7a3c5c53d04d7800d707c62bb6baa8100d5c8b4933113da800d365361be4078d600cf82192bfecd6cd00c9b5525fe6a9d1a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,77332,0xd55dbbe04dad5ef00d564e0302405a1500d56990f892ad35200d34458f4d5e552300d369a5939a450e600d37ee640057f2fa4ecb99e37a9cebc8900cf2dfe56074aa8300cf9c922069e782000db8d0d95247251500d74dca1a63ba10a00db4449e2dfee1b800d70a4be41c190f500d9df3796fdc950900d56cc30e6dbb75d00d92eeeb95af9b1c00d38c62b4d6a570000d70ac118ff2dd5900cfe03ebae3bd1da00cf0d6270f83008300c58f8051eb6d9ad00d55e484f5a203e000d5656c9f307880500d56a1d679f2014300d345085af8dddc600d36a54f9bd3d98900d37f95a62877b9d4ecba19aa6031e83a00cf2f29dc46922b900cf9dbda6a92f05700d9f26e09a2b84b000d74e3da9995b2af00d998da3b1df0aa500d70aaa85516968f00d92f32b16a5c5db00d56d4f7d7a2e54d00d7819e48adddfe000d38d121af99dfa300d55624868f9c10e00cfe16a412304a1000cd46f91971e303000c59424d60de3b2b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨530,82832,0xd30ea0d8fca5cea00d31408cbff4388f0000000000000000000cfd4a727bb441fc00d103c4cc14d15670000000000000000000c93d85fc1bb31bf00cb78f08f9a2464600d970691476b8f4500d52dc8477a3a92c00d91851e193d56b000d3bf23d2ea0684d00d77e8b300f9307b00d317c6fb5f9bc4200d5bdcc04335944c00d11498d310ee81400d369b6d63199c6f00cd1750a2cd098de00cb2203e684f64d400c1c990234c37baa0000000000000000000d30f73478d73fc600d314dcda3ed53af0000000000000000000cfd63b38687d0e300d10495dc55223e60000000000000000000c93ea2719fcfc9c00cb7a43dfd14197f00d7d0b060fcf58ca00d52ea1d6b445ba600d76344b96de6f0b00d3c06c583a6839900d5e67dcba38c54500d3189c24d2d7e9c00d51d0ccff83f63200d1156e597a41a6500d1d17e9e06e749600cd1816862d556e800c977902ce6d73f900c1b808398f8d2ae⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨563,86398,0xcf7f79b53c5a463000000000000000000000000000000000000cd41685405b1a9e000000000000000000000000000000000000c7058e7705886c500d723289e25ed59500d1d537717b4018700d5a7e858cb01a1100d14babe1a40ba3d00d5123f70911ffda00cf85e2fb9e2548600d32b53f2813921d00cd5f98403cf5f6b00cfb5e4daad47c1800c90cd327d9b416200c74da2d37a77d3e00bdbe0a78e8726b6000000000000000000000000000000000000cf810a1c43c3754000000000000000000000000000000000000cd4298c2ab18a55000000000000000000000000000000000000c7049c1a818442400d57055fee7b659a00d1d72d24b61dc3d00d50d85091a6e2bc00d14d0bc5a15694000d35dffb27e2f2e800cf8777587f40bce00d1805f5a3ea0ebb00cd60d802505676400cf1b5f342f90ca300c90cd69032ece3e00c5b3cacef35496200bda1bf6303be83b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨610,89254,0xd3061ca7be2ea1a00cf4a8e800d2df2300d17220a875f7bee00cdc0c9114c696de00cfc982597bf279000cbef1611c37b34e00cdd312561e8136700c98cd428c900faf00cb2bf7cf21da72400c39936943e5c3c900c1b69cc6dc0aad600b94b9f2c5c8ac80⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨496,92219,0xc908c160566dd2800c91183d3d1e5c0400c917449aec2eb1400c5394dc02ef4cbf00c5716af2a062bca00c591640a82831004ebd1ea2a00ef559400bf6da33a9d52eec00bfec4ffd2a3fb4700d10cfe75426812300cba6421614fa75f00cf6b7edca99cb0300cb1277188616cb000cda71361e6d044900c91b2fffb00c6ee00cb8a26a7047b4df00c5a5ae01fc2cc5300c7aa3db28c5f90900c11ceb5478164db00bf248b579cc18fc00b5af39a088172b700c90b0e61a1cd36b00c913d0d51d4524800c919919c378e15700c53d5aba4046f3900c57577ecb1b4e4400c595710493d537a4ebd337e00f05869400bf749bddc466db300bff348a05153a0e00cfeede0a4cd8d4400cba941e98f9444300cf508d3b9c65de400cb1476e661b33ca00cd89e28c029d7f800c91d7d00fb6bd3100cb731fdea56007000c5a9bafc0d7eecd00c79cdbc9f073a9200c12067a60ba043d00bf17a5ca45c440000b5c0027249eede8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨524,94613,0xc5295d85e1b77dd00c532d456fb593cc0000000000000000000c16b7b113d1ce8300c1aa07dde88fffa0000000000000000000b9bedc82c0ec27c00bbd95a0aa44333700cd3e12bba758d5700c7ee0a251a5420a00cba2ee8800596fc00c738a1ab8bb3b3100c9db415aed098f400c5396c8b34f399600c7b81f4c5e7049f00c1d3c77ab12415600c50523f0ded6bd100bd5699d9eb2177800bb71c5c0e6c485000b3074afd1e89ddc0000000000000000000c53566919c518a900c53eeb019c0a2370000000000000000000c180520dfb9f82000c1bf31fd31cdabe000000000000000004ebb17ce11c8f8b4400bd0240c9a9546fa00d1013125bc50d4900c7fe9cb5752099700cf52bedff84851500c74376b7d7fa5c800cd8049d885aabaf00c5458c7d6f71d9e00cb63e14ec05ccbd00c1e9265b1db1f9000c7a6501f885f45f00bd6cd5d40942e4300bf2afee6fa98e7a00b32e3cb29a6340a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1160,95648,0xc154b20c1e27c60000000000000000000000000000000000000bdc794e6740c8ec000000000000000000000000000000000000b768e10bb5e18b400c9683023530c90500c516740e4431f9000c7d60f3f1ae264f00c35d809d02fee6600c7093a9bc8df93a00c15d23d7ba762b800c3edea49647193b00bf037d8a5bf577600c12d13bf4d8637000b9567d2a28c65c900b7a0bf9cee4d9fd00af06389e8c3a09a000000000000000000000000000000000000c16f7441b275d3c000000000000000000000000000000000000bdf932d61bf5f17000000000000000000000000000000000000b7e6dd6b2b5bea000cd233eec902728c00c528316da4a0aa800cb7c165406bd0fb00c3751aa7c07a22600c9acecc7eed990b00c1781c01106175700c78f60715837d6900bf1cf20e5afc90900c3e6e5ef5f5f0cf00b993566980c26d200bb50faefe4b0c4200af7512eb05be6b3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1288,96016,0xc94541b66ad3d5e00c155f2ac3a5147400c7a6c1b99c60d6d00bfae9d79f02e17b00c5da0ff21d0733800bdb15f747c7c6f400c3b245e4b5bddf500bb3f75ba79b9f2b00bff66d5ea9a935e00b58f6c88049e57b00b74fd52a3ecf8be00ab719758738a52b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨734,113147,0xbb8cfd762364d5800bb9bdea4c3d229000bba5a467ce0d34300b7950b920e365bc00b7db5374de802c500b901af7e6ce6c984eaf89b51c1ec28c000b1bf9e707aa581400b32cebd6be73adc00c58da87af11794900bfe5b36fc65460300c3b6c3fe40ac39400bf0104a912ebcc100c19ed659934fac300bbac4cd6cf1c01d00bf40372d48a4e9400b90e641ef2abc8400bb3690f396fe1b900b35c1d43167563d00b1ab12d617154c300a7d6a9b4c4e4ba1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨288,110910,0xb7b2c545f7ae44600b7c1a09b7fa55320000000000000000000b3dcf8d2a25e2c500b51629e205a07950000000000000000000ad0fe704872366600af191c5f8cd693900c1983296a9ee32300bbee26315e6465200bfcb9072710aa3e00bb0b4afb4f8554900bdbec1018af274300b7cbff9654e53e300bb69276a11b2a7b00b530a1237c918ed00b7841aff9a44c4d00af9a4dea6d7710100addbedc7da715ea00a3fe016f5162dae⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,109453,0xb3f27eecba69fcc000000000000000000000000000000000000b12b63c717c84e7000000000000000000000000000000000000a99fed40bceaf7300bdb4d04282c9e7f00b9080f98b9f299600bbf30ff4841746c00b72275e0b0ef8b400b9eee85aeefdd8800b3ff3f4f8ce14bd00b7990724f9fd8d700b1540241d1c1a5000b3bf550c5a46ad300ab8d5f22cf3b96200ab065173fc76332009ff1343819ce81c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨358,108894,0xb9e4f582675c34200b523922050b439b00b9161e47d91fbc200b341c98c22544bf00b713c65aa40d09400b119d90b9d8ebac00b3bfe5279fb129000ad62503efc841c700afc94f19db8a5ed00a73c9ce6089092b00a70206788bbfe58009ba38b7c64359a2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,109803,0xad16934af7519ae00ad208c813288ac200ad2719619571d1400a9150bfcc11548600a9472621a2bead200a963b24b156a2774e9fb36f017f5c89c00a316026eb8590f700a37804ee630ae8600b70fe766a9e6c7700b14307fd49adb9e00b5341997e8e449500af5f0ddfbce0df900b32a89e8da9589800ad2b8fd36f980c400afd00b5eda195e400a975cfca70b208d00ababe5cab8c85df00a3b4008674d70b700a1f26680fd3db1600990aa5466e38cf8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,110863,0xa92fe607b8f740500a93a2536779becd0000000000000000000a53db1cccae9c7d00a57553cfe215e2d00000000000000000009d4b01f5617f028009f608f89e80494300b329f8d40cb100800ad5de628102156a00b14ed2f1d2e48ca00ab79608826a21be00af4351f9a1c154a00a9414b210a88be300abff852101e9bb300a59a775798c4cef00a904d967aa7d54e00a101c669e958b1c009f2c8142d264f3d00953b3c1055080d4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨297,111114,0xa5574543fd71804000000000000000000000000000000000000a189d72b07982e80000000000000000000000000000000000009b043f5f1eaf97d00af463b99a55ace500a97c2ea6c29ae0e00ad6e6f024deba3000a79a884ba7dd41700ab638b68e83631b00a56021014de2e9000a91cec3dfd91afa00a1c1f1b70b4223700a52a65a3f6028c4009bf67f976ce61bd009b5839a5f69689b009135c89c9b5e1d8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,111281,0xab691c65c896ca600a5a194eb1f4a60000a994d1babdf41c900a3c1ed36fd9861e00a7870e3ba3a4b0000a17ede0d8f9fa2400a534168b273d038009dd03daf147f1ba00a130547b544137e009790cab0aa276010097552a47cd20bab008d0a08b81e3387d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,112356,0x9d768ca0ff145b3009d8418f5b86ed95009d8cfedc440795c00996a70f029de53e0099ac1674d6fb2c60099d17e02edb71294e911b85853da6811009363db56cccbe7d0093dfecba738751900a79063120c55f7b00a1c981e4cda231700a5bb206d0ceaea6009fe545b61bda6dd00a3a29470c35b0d9009d930ec76053daf00a13ca250b1be73f0099e93a50b7896be009d1c2b8a3921a16009515ed7b4007afe00934bd706a3834330089580fcf6246289⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,113326,0x9996ce8f555535d0099a4a303a6d4a620000000000000000000959fc5907c6c9730095e89eb895403f900000000000000000008db3249a8afa7f2008fc72f17aa1b62000a3b206de8de94e5009deab5627b0029f00a1dd071bf3d3363009d02bca29c776ed009fc22e5585ac6fa0099ae49300122365009d5bfc648db0e9d00970ca05a4cfc24200995b1f92cb61d2c00914b1fe26a96ebe008f934efd22aea6900859a4af7474c71f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨272,113404,0x95cae77cc5b1c4900000000000000000000000000000000000093025b455b43b3d0000000000000000000000000000000000008b576f0f53c92c9009fd7782683f7f59009b08d77e0ef87f3009f0373289ee01170099183031554cbea009bed3d9607bc91d0095d6cea95e911ac00998371d805b9f740093271540d70286f00958e9a298cd3ab1008d4645326f0e56e008bd058f48486021008195fa817e8a9e6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113399,0x9d03b5ad42eabab009721e29a7c8acc7009b1dc1dd2cb38f9009532924ca41dc9600990f02ec04052dc009300317a53b18670095a3beb2826c135008f31e9a168efee1009199374b88ce4400089091ad7f488f270087bc5fc88f1edd7007d489e5968c42b5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114068,0x8dfd094b0326d12008f07328039d0693008f0cfd413a02e9c0089f387c2469aab8008b237cf0415e30c008b3b13297297c1d00819785d538363010083fd3f34427658500854b2675714a30b00991cce9459a5ee100933d2109628475c00973696ae5fda44a00914b7b35ba99331009521bc48d07368e008f10d32e4d883060091b207d4a29f638008b49e5e44927581008d86e1c2535d8a200857bafde9c91c5c0083a5a4cf82424b40079d325f13b6ccd4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114399,0x8b170a08f7a624a008b20177a43134a10000000000000000000872329ebc196b7d008752a4adcbe263600000000000000000007f3542ace4e347300814d92ef1efba120095307124edd471e008f5292c16f59a1300934bbc9f992ab84008d622e035da444000913778215b59be2008b26516ce589287008de0c9687b96cc2008771d1301a684810089e4c3e9c526de20081d49f60a67a6c700810ecd099e625410077216742ef7db28⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113804,0x8735d7429bf1be0000000000000000000000000000000000000835f20281188e150000000000000000000000000000000000007b949a9eb18ceff009141e8eac86f4cb008b66393a304ef49008f60ca99737e64300897991bf31b2e92008d4ed59d93c807f00873d9cdbd4c4cdb008b07267f861756800838fb5dafe6e35b00870fae4024f1d61007db6450833b5bdf007b9adb6f112ca4d006d567e66a2fb140⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113450,0x8d5105bb076c56600877712f6365f3f2008b71e7ff6bd7ad300858ba69f74f7fcb00895de031aa160ee00834975d0628006200870d24cc6aa0906007f8284fe73fe63e0081fb665c9db058f0077e9860346235a400731458fe6a82b1200654b4199d672f14⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114489,0x7f2035e3a5e12cb007f2f717ad373fa2007f381170cb518530079d4733d58c6ce3007b2c124182f02a9007b4c7d1809f5239006f34891824fec2d0073735c46f506d6a0073fbd1f1bab80fb00895caa76aaf8cc3008382837ea9ad931008779120e36ade3500818fc7dcf4c4ef1008558c47189cf099007f3df1e67aa4fa20081edebd1fbe8fd2007b60f7e6632e30b007d7e1f81a531bc30075263f408a1efe0006957c837ba01f3d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116255,0x7b145e975fe2749007b21ac73d65af77000000000000000000075c038db77345cf00771fea5dc2dd18c000000000000000000069d0cdd7e3e2d13006f7eef6ff842d6d008558a2f6e323a48007f7b8cf17ae27a000836e93c964a1863007d816d1f95d9cae008148b995fc65846007b2a7f47c6f5dc1007dd3f8bd9943a9b0077473fda314e07300798bc6d9e37125900712f8b2b7ffa0730000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117388,0x770caba2db80bb200000000000000000000000000000000000071df44e46e86ee100000000000000000000000000000000000065df4a9beae761d008149f309f09f378007b69db76856be7b007f5bb2d3d88be9300796bffa9cefcdf1007d35234ea4b1ccd007716df2e225a7820079b792eb2858758007329b11545c4cb400757f6b34952635c006bc9ca5534d55570000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118202,0x7d35ed829519853007752e23ee75b8ae007b43e974cab5d86007551947d383844300791bddbf542087f0071f95c048c50af7007586421ca123e7e006de198bb01c0c8d00713317fe42ae06600631e7daf6529c350000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2943705302905293733736343734070886720803542825509140582921287

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
