import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,30⟩
def factors := Factors.ofNum 4282 5249 4457

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨57,65538,0xd5d0021c7b2a7bf000000000000000000000000000000000000d72e2d2215e31f4000000000000000000000000000000000000d76007212a81ca400d90de125e217f6b00d50644525f2b5b700d96838381805c5100d55e331f295ec9200d9e04140ccf3e3900d5d083d258609f100db3f3b04cb8073300d72fcff9ab80f3500dba03d252f2e92e00d76c2722569b5a600dbba0cfd702566000d1c6d306393c078000000000000000000000000000000000000d725054a8812e5f000000000000000000000000000000000000d77d69ceca8ddb2000000000000000000000000000000000000d7bb38635829a8600d57952b21395c0f00d54b702f8c236cf00d5f795cc978857600d5ba74f871dddae00d74f8d60bba058e00d725586717787e300d7bd7d5ab79289400d77f828d2fb96cb00d9208001fb8dca900d7cac226d8bd2ab00d91e8309db50f1100d1f11ed18e2437a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨159,65538,0xd7a0c37e620bfc800d758116ec86261100d7c53b7714da83200d77330249e302a100d7d9ad3c937781700d778c4232d3f42100d7cb154a49f415000d753b9e4c86b96400d7658c5f2a7c7dc00d57086dda3d76c800d354717eaef45d800cf5afe122592a76⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69094,0xd5e94a3d964724600d5eff4c5627647000d5f455924923cbb00d5263ff5c3cd08300d53e450071e5a0500d54bf4a44e475f500cf504675406d6b700d17a5381171c31800d1ec6801a47c3fd00db85365650e937c00d7547c96de0c74f00db672e2d849439000d73562cec07129400db33f7ac05035f200d5f7512a4c94b1000d9d3db447853ba800d554a3ed1a2649a00d90c3ed7a9f218c00d3191cb3d047a5400d34ee045b07644600c95a0c6b92d201b00d5e66c5ca185e0600d5ed16e46db503000d5f177b1546287c00d52416859b053db00d53c1b90491dd5e00d549cb34257f94f00cf465836018ee9f00d1755c6177acf0e00d1e770e2050cff400d91612cdd4245fc00d752add5342014000d90163f6b5ca36a00d733b740301c1ee00d7baa10eb028f3900d5f4734957d36d200d7518c8937aba6600d5527a7cf15e7f200d5839c7ce33ea5a00d316a124009004f00cfbf39a200fc28e00c94585b42bd84fc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨604,76369,0xd3ded5e959492b700d3e5c3b7678eaae0000000000000000000d1f40e8c9becca400d30dd5c01c4cf8d0000000000000000000cbe404f5d88f54a00cdeb53ce255e37c00d9f7ed089c0de8500d5a97c582bede9f00d9a27488af4c07700d55a09eed1741e100d93db37b7cf0ab300d3ea8a7cde7d9d800d7a4db4865eabba00d31ad7f82967e4200d593db81756b07a00cf59adf85d759d100cdd086c5cebca4000c59780ce152efb90000000000000000000d3d867d69bc969800d3df4d2863e2d660000000000000000000d1eb101386b183900d30940544932eb50000000000000000000cbbfcf9a236a65300cdd7b19936b34d400d76a7d8c89a29b600d5a4aeecba238ce00d72e2cdcfecbf3100d555f01c30a1c0800d5cc320253d9b6500d3e40e25e62251600d5322aa0d3ea86b00d316347877ba7ab00d326b2423a9eb4b00cf4f650ec595bed00cb47198f0bfb1e300c54c1bf62fdad82⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,81612,0xd189af9e1dbc3be000000000000000000000000000000000000cf7647219fb2e5d000000000000000000000000000000000000c99205fbeac29dd00d7f366995e09a2500d39b6eca40426d700d782b1706459afa00d336a890b44ee9b00d70dac9f16f5aaf00d18ed59074473cc00d54171ad6e4e8e900cf9137bbd21b0bb00d307d322cce86ef00cb6c78cabb100fc00cb15e4457969a7900c18fd4b416d7deb000000000000000000000000000000000000d17ff6379d283a7000000000000000000000000000000000000cf697c2e2dace16000000000000000000000000000000000000c9655b0a9f32fa300d568dfd115c0a0500d393821ffca1ea700d518b303cfa93e900d33026a3fbf786b00d388d900f3f4dcf00d1850d82fbe15b400d1d6e09b463990b00cf842249bc7e59600cf849b51eec986a00cb53919b089503a00c78b3d1bf44b03700c143898891f034d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨445,85852,0xd32c94793d3723500d144c530c28426f00d1bb4aa918acaf800cfccc336be3152200d12163c8c8d231500cf0db7d814c75e000cf3c1a45c4e5f8800cbd43863feebc0a00cbc0b2a46b9288300c71a33f4f76f38a00c3b6e901350314a00bd0603bf89108f7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨307,89707,0xcb38ebf2181faf700cb427746d50e09600cb48bbfc926dd6800c7900d32fde3ec100c7d242c4d7612ab00c7f7fc670a576f574bfb0f0619f44c9600c305f6f37ca821a00c35d52945d4d5d700d320fedae366b7e00cdcaa5b940f476a00d1925a0afd0d82a00cd33fd5cd9650c400cfe6b2fd1ba1ef500cb4d0143c56828d00cddc72ede322d7900c907f6652e2419100cb187fcda20490c00c392c94e67b67f400c1d071f63c8f5ac00b9781dd2c1da23f00cb39b0bbe2ee32600cb433c109fdc8c300cb4980c65d3c59600c791786965bd58700c7d3adfb3f3a97100c7f9679d7230dba74bfb954cec62d9eb00c307560b9e9652200c35eb1ac7f3b8de00d1764a93b5cc66900cdcb98c9b32b06400d10629405b984ae00cd34a31b2acf55d00cf3eca7192d2be900cb4dc60d9036abb00cd3b5ab9803ac9b00c908ac006210cf400c97c76d4f9ab0d400c394286689a4afc00c137642a06fcdb500b97bf34ed45b5b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨420,92590,0xc77738b96e9c78100c78219516db5f370000000000000000000c3eff6e211dc54600c51e1a0480574ac0000000000000000000bd69d50a14780ac00bf6503f29695ea600cf7230cca5a78e900cb21feb3914d2f400cdf36ee20524bc000c978f0dca96bb3c00cd24b176001ce0a00c789ab5cccb87e000cb1b36f580a314700c537810c80ecb3700c7697f9ae8eb7a900bff8f646730376000bf3f2ff8889da3800b5ed633618305b50000000000000000000c778d98a29a4a2300c783beaf2451b0c0000000000000000000c3f23a21ddf44bd00c51f4a339f399870000000000000000000bd68caf4d326a8700bf662b1823a283800cde08620ec522eb00cb2335459f1d2e400cd462ee195dc66400c97a83d3e241f9000cb801206a66b49000c78b53d4353ad7c00c976a872c18718f00c538ba78c92342300c5e4bbeb791ded600bffa5f9b360542200bdaef9acc824e9000b5da1d06f3d6838⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨458,93849,0xc3c8b2db686c471000000000000000000000000000000000000c1477244b4f848f000000000000000000000000000000000000bb32bb083c21fbf00cbc125799d4788200c75de2cd6a5923900cb2b7470272218500c5c1e458f23a12b00c95c3ad3b2003ca00c3d2ee61160dd2e00c751ae418691dcb00c16f6e09346a16c00c3b714018f9e74600bd0dc30759d03b400bb84ae4fc14e04400b31910b5c7daab4000000000000000000000000000000000000c3d3ff203aa496d000000000000000000000000000000000000c1512aab9cf41fe000000000000000000000000000000000000bb443270c62780200cf002e63f19940900c765d8e881ba5c400cd559a2b90241d000c5cc270c7cb48ea00cb8d3dfb4da5d5000c3de4305ce9f24100c98135502f8a94600c1793fa00288db600c5f4e08a67dd39a00bd1763c02153f1000bdbb62f86afb07500b314d9facffdfb6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨981,94324,0xcb3117b128c8a4200c3b1b672357dad100c994ad586de041f00c315bce8fea056f00c7d3071312926ef00c11ea158be22bbf00c5bd5f49b8ac10b00bdb5802b8f59d4400c313cde065ac78300b918694dcda232d00b9e9b80156b1b7200af3ffc9b777fb10⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨588,100204,0xbd668d32423b68000bd7223c3b5a1ed700bd79c01f21ee31000b9ae1690f02aec900b9f1b31cf01471100bb0c1ca4b97ab9374b31a3174f54880f00b520777f4e1854900b57b363c28a1a5000c5e45b56f039ac000c14ad0a67cefd9e00c52dfad95e8ba9700bf8d2d9f0bd5d2800c34673526359d9c00bd7eef863680bed00c121abb3cbda40e00bb1855bc01e57cf00bd48d503c49194900b5b2bfa3cacf88b00b541ee4923482e500abd6dcece33b02c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨312,101335,0xb9b34cf8190969000b9c0034ccf8c3180000000000000000000b71539f09d291df00b73d047a7a18a210000000000000000000afb2890605bbd5f00b18cac982cb20f600c3284671dfbe8b900bd8d2573d51bb3700c16e050d6bc907100bbd934fde74944600bf8adf8145d23c700b9c8de22d7141c300bd65484838b26ee00b75781a84706ef400b9b9bae93f0e9fb00b314b81abf231ef00b1a35fe353c1ee100a91a0861e8a85ca⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨369,101489,0xb710fb812b22f65000000000000000000000000000000000000b3786fd9c766a37000000000000000000000000000000000000ad67815f3580eed00bf690cccc4b4d2c00b9e00a4ecdc41a600bdbe3fe9bfcb30d00b91e9a861ef278900bbe40bc81355aa200b716efb8f5394cd00b9baa8541f27e3200b3a31bbc7a485e000b7149721d868ba600af2d70f5e00892000adeffd645e97d5c00a534cd52bc073fe⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨450,101694,0xbbbebbd794ec48a00b7261be62ca7a5e00bb135131747a41200b55e11194ff1d7c00b928e341e6e9e4600b35185074152c0f00b70a7b795a4026200afe4372e54f033900b33ac8e80036bb300ab231249aa4c8c000ab132044e79904200a12a67005aed356⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,102810,0xaf73c3aac9b856b00af7fb533526530a00af878d4d08f68df00abb29975e56f38900abf7120f1ec022800ad0f0acec459db874a506b81feb0fd4600a7176ad4531c94500a77185413b7464400b9159015459087b00b367e8f19a0951900b7516d328684f3e00b1a57921a1cfacf00b563fac5a90f9b600af8ce5680346abc00b33450b4ecf047700ad1b6bae238e3e100af547bbc1f105a300a7a8aa19617469a00a73dd7aafdddfd0009dae6c3bdf32e8d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,103723,0xabc2b121aa6e72900abcfd8624da4e900000000000000000000a91792d317c517400a93fd50d85cbc8e0000000000000000000a1af4a1c530de2e00a3835c7d9c0c0f500b5500ddc26ab4be00afaef8c65a8278300b395a43d97f791e00adf5b5a298f616f00b1ab75f90df463000abd901ad1afcf7400af7967ffca1956100a95aa236fe930ce00abc5dcef0e87b0600a50ed9005bbee1f00a3a998d43d99d26009b136a038256391⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨340,103818,0xa91a505b480f0bd000000000000000000000000000000000000a57be3a8a6bc64a0000000000000000000000000000000000009f6873fdfdd7ed600b1985ec0eb626fa00ad040471cc4808500afed655e87bb5c200ab2f757afd8d4d100af0576585f86d0a00a9207a0aa1fec8500abd2f0d2c60a83a00a5a7040b5c3ace200a91cab82c112af300a1296c85c3e60b000a100a871b3a8a380097341fe22305ae2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨408,103970,0xadf86d6953c665100a93e61349e2104b00ad3018b9bca73de00a772aad2f77ae0a00ab40c04b06425dc00a55d93f22c3159900a919ae639c58baf00a1eb1664e4efed100a54662d6375389b009d26eb394207399009d224b26d2bc666009336165cd6455fd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,104986,0xa1841bb41b1f14b00a1907a78812a24f00a1989a50158f60e009dc107e0b2ef924009f033c9eb60efde009f170544e9a640274971630425a0a328009921d016aaee04a00997d1b6868eceba00ab39a62b165ab1700a58686a4220b4dc00a9758e577117b0b00a3c01d10019447400a7826cb3664624f00a19e234b9a9645400a548ed0ce2bfb70009f23931d2da9f3000a1682a86ca96d260099b4fad98aec59a00995c43de95b0188008fce4913ac3264c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨243,105721,0x9ddc24b2ffcaa51009de9d660f4484ce00000000000000000009b25c1538638cc9009b4eea9e3e55308000000000000000000093d32bf5db44a9400959a7f0c4f6a1ad00a77d4b2d22ca23200a1d6513a13f46bd00a5c3dff02c7d7fe00a10ce3c1d94d15800a3d4477a76dc4d2009df35fcf48d2a1a00a197cc3ae66d53d009b6a4ef69788c68009de760241a5544100971c111e3825df50095dcfdaaecc16c3008d2ef00e490af00⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨305,105621,0x9b2e5b7966a86b8000000000000000000000000000000000000979543ed6dc1e02000000000000000000000000000000000000918c8b9c02976f300a3d2e90166e41ea009f1e6320aa98f7a00a315790a8d46df5009d48fb61adb672c00a121ddacbe81db4009b34d3fad002c6b009dffd897f620d7d0097c1c2e684813ab009b36d811007b73b0093401754e3bab29009325ad9fdf725bd00895a576c449d782⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105613,0xa12339f49f84160009b62a6b2ec3b70c009f59f64ea12c08100999714a16cd9a10009d68578ac33e6ef00977bea92d169252009b39a2a4e0aa8cc00950a11d6e53361500976b83874e1145f008f475f3f513746e008f51e767c984fe000854ae87209853be⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106204,0x939dd48393737650093aab35d78449a80093b34a2ee194b87008fdacbd5a93272c009111afd83e3a04900912633a1f429e57008795848ff89ee74008b21ff80e7fd713008b807fd077eeba6009d5eb4eecc3a2bc0097a96a707895cc6009b9c50eb51268e20095e1f872862eb570099a5aa550b5864e0093b8fa4f2d595de0097631c92c9b6c1a009133182042159f800937ff8547d2bc56008bbc6fad1f755200089d140b5fef6caf007d6e9d351956473⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106796,0x8fd2f542853b8fb008fe1323a350c56100000000000000000008d107ff9803ef14008d3b5551a2a305500000000000000000008360df0abc62bf000872e3741244820700998b55ce8bb238f0093ddda0ecc57f260097ce6d8910b314a00930d7c660b0d1680095d7bb90335587f008feaf7eca6381c600939160be2869fb2008d5769d15539c50008fc501a9361d76e0087d08f62fbe39c7008309d44d1155eb80075c1e0ca4b3e93a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107028,0x8d084524bd42b0e000000000000000000000000000000000000893d66c3dba783a0000000000000000000000000000000000007f62294b7a213ac0095b9552293f374700910a763c03ab4c700950163197fc4050008f2b9d58556a3c500930548a8d1c1a45008d0e9704d68ef18008fb6c8d48f618cb008969b3f39f63abb008bd6bd9768a4542008361387acca8a350079b10338326782800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107890,0x91e4f5e74556354008d23d1a1a5a7fa9009117869b9bf090e008b433bca8e71f3a008f14df76e1a8d9300891928cfc270720008bb6ff40826dcb500854b899bf40f65500878d412cbf2ea61007b9b999399ec3470000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110346,0x83d44dc62a885fd0083ee4d8cb78dd480083fd061247a23fa007f508299277011a007fc17831df65f53007ff914deaa79cba0071fc970c4e8b2be007736f6f053b06320077a9b3c6e54815e008dfc75ddce2633600892f0e5d09c70da008d1c4200854ae450087432594ab3fed8008b098e35611537a00850386eece04d4800877726c9f84d72b00810e1b7524b53230081dcc701da8a6790077ed88cf7ccbae50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113693,0x7f99dd65e174169007faff4b9362971a00000000000000000007b0bbb3571a58ad007b73ba32b80aeb300000000000000000006d7f1771608eb1b007340a8303172df40089e981ded79063b008520091505a6aa00089089d5332fce7800832796c1dfd8ff30085d8a531c4b0525007fbe98923050ec800833ffb33f49ee53007bb3c1498acd256007db61b77d9102ce0073fcead24920e820000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116388,0x7b63fe2e6e901de00000000000000000000000000000000000075f7b85b49f70ec000000000000000000000000000000000000698b083541a32020085b77c7d08d8581007ffff1275f8fafd0083cf97369416d25007dff652fd1fe6e30081920f506ed7ce3007b740f4f11c3dd2007f0a09e257e7a7200775555d293b3779007981e80b02c8d1e006f7f568b65cd1aa0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118383,0x8177ddc00741acb007bb28f4c5381134007f852e10cb193f70079a9156f1063dbf007d48edb2c4cb502007729fcdb15e966d0079a2c44266e35d80071d97297f6678080075226d7dd5a44460065d8407378717390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1217816688513628948465755680931140301179072330102531900102437109

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
