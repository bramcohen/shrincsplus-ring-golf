import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,27⟩
def factors := Factors.ofNum 4291 5303 4473

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨62,65538,0xd5cd74a83c590c800d5ce330bb0c52620000000000000000000d72a549903f49a900d72ce8a508eb53b0000000000000000000d74a4643ef7ed7e00d75e16196c451af00d90cda18d5d8bfe00d5054582dd5ddf800d966d7fd9df6d8600d55cdd985762d9c00d9de63ff0b22ff700d5ceb4c18dfb49400db3ded28c99369f00d72e8b7c9e8927c00db9e3ff0c84e61c00d76a361a985eab100dbb660f6d9fb8b500d1a9eb9c8634f710000000000000000000d7269d7443018e200d72718b33486e850000000000000000000d77caaef487314b00d780017b98204200000000000000000000d7a4077d4edd0f800d7bdade14497fef00d57bc0d5f14d6a600d54dd21154a4faa00d5fad2940a06b9100d5bda1436224cd200d751b011f9f2ce800d7276caaa6d1cbe00d7c03b14b32fb0600d7821fbf94e4c8500d922103857fa89900d7cd6090c92057800d91eddc62f48dfe00d1d537ae9729712⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨80,65538,0xd72c2ad1cd2eb07000000000000000000000000000000000000d70b217200d857a000000000000000000000000000000000000d3f982b9f27f86e00db2b3796aa34c1100d713010d1b4bcfd00db44edd9d02f4ff00d728aafc35331d300db52eac8c6d9d6400d72d1ceb33c533500db474387bc177a300d70f633f3a8458e00d9fcd8f1282b28300d5270fd214a745900d5f04e18b3fa60600cf12d2efa462572000000000000000000000000000000000000d77f3c550fa770c000000000000000000000000000000000000d754a5beae77765000000000000000000000000000000000000d53f1677f5509a900d7abbef2c2d4d2d00d75f60a64a8742700d7d124326af86af00d77af837c3c830500d7e5eff0bc2064b00d78075c5d268ede00d7d663f048d9f6900d75a28afd1d217400d76d1a354693c4300d575dc6bb2fb6d000d35276eb9e0dec900cf52cbd02e4b8f7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨197,69130,0xd7bde7256b9b84500d75b68e1507491b00d79d12241ac3c6d00d73bf036b6e2db500d763ea67366409e00d7017109e04a4da00d710d259d809ed400d55d41191ffd07900d53b579e717b15200d30bd54943bd4ea00cf94746d7be0fbc00cb03cdf37658138⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨328,76436,0xd3dd6dea332368700d3e68a08cb6759100d3ec85b4289593d00d1d80ca4e4d542400d304b7d2b776aab00d312c9ba695053e00cb6dd092e8d98d300cde86c732638fcb00cf471f1842444eb00db0183525d011c000d5b2acfa97582ec00d9aab757717d16a00d5607e9a5d6843000d94251ff74a739100d3f09938478cdec00d7a672ee609a83400d31bb75e32a7c6000d58f79dc4bd7b6400cf79dce44a7e21000cf23bacf021d1c000c58b12c9f7053f800d3dac1ed18d5e7200d3e3de0bb119d7b00d3e9d9b70e4812800d1d49918b72cc4b00d302fe0ca0a26bf00d3110ff4527c15200cb61097c4719d9100cde208e7d55922c00cf43ed5299d461b00d77650dc965db2b00d5b08787cf6ca4100d7375ef22294b7700d55eb933d28ef7f00d5d7e69d6f4e4f100d3eded3b2d3f5d500d536d0079615ac300d319fd981bd387500d3275b785ea3d7c00cf76ab1ea20e34000cb942d07266223100c5790558adacf3d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨460,81629,0xd189b99e3ce612700d190fba4aa7ad6d0000000000000000000cf694cea8875b6700cf8cb1eb4045def0000000000000000000c9221615aaa563f00cb3cc503375be8600d7f9e0a5a7339d000d3a09ce15dc427200d787a2ae7d0244600d33aac9c987b51800d711d7aa6e8f49b00d19601081ea371900d54a52066c7514d00cfa40f61655c80600d31b09bd8cdd0a300cbc859c8a694a6500cb187ab112ce23900c1de30cd78743da0000000000000000000d184b612cc4052200d18bf030a039a770000000000000000000cf62f8ee43f127b00cf863a842d12d190000000000000000000c90bf23c3bf47b700cb30b7333f4c98500d571574af33b97500d39c3b5b104523b00d51f3466a7c5ecb00d3373059f15f23900d392e6252d38c7200d190f030bbb201d00d1e86f3d14688b300cf9d8180d9a194400cfa4936986594fa00cbbbb1d064f3de600c7964cf5e38724200c1952c7f29c2cf6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,85212,0xcf25e692e7a9152000000000000000000000000000000000000cd024ad43b8ab7f000000000000000000000000000000000000c5ed0169404d80000d5a7729c868e66800d1571147311f70600d539651ebfeac9100cfedf0f8f3c472100d39ea6fb3fbc03f00cf2a719cdb8f52000d1d237c72c6a10500cd183034bdbde2e00cf655e5403f331500c7d399814a64fea00c751f631c7f508800bddd428fdb235d6000000000000000000000000000000000000cf1f2545699098f000000000000000000000000000000000000cbf4099b1424416000000000000000000000000000000000000c5b8a0386c4346200d33613361c621a100d150f100c5c737100d1cd3879a61a89600cfe458edead2dbb00d1322ba7abf081500cf23a4a0cfaca2e00cf5a3fc0939743500cd0fb4424d847b100cd0b31b6cdeb4c000c7b6367d8dd7a0500c3ef0b7fa0b578100bd881865f433ec7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨463,88249,0xcfd0d63bfbffb1000cdebfc4fde1daf300cf4d082d90e3b3200cd52842b126a10300cda41e35f435b0600cb7cf0644f75d1300cbb957ac54b582600c93ab317bb0e6a100c92a687fc225a4700c35db31dab72e5900c10daf22c6e607b00b931aae9cae1c75⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨318,91359,0xc7a6f5e2886c99a00c7b470bf43a4fb000c7bd4b2cbb8def300c5039c43567183e00c5301c628f7789000c5497775eee56f86ebd072770a7b13a900bf42892757d648200bfaec9ab0aeb9be00cf9e80fc28bd5ac00cb467b500b12a7100cf1b018cdfd2a0300c9ad66f4bd8ec9000cd4e3ab1f79e95f00c7c35346d514feb00cb3ddc912347b5a00c5598e76ec1c2ad00c766211b29ca74a00bff109f52691c2600bf14e1313d73b3a00b5b3ae7ca3a7c7200c7a800551cfd32b00c7b57b31d83594100c7be559f501e88400c5048a81742a20300c5310aa0ad3025700c54a65b40c9e0bd6ebd0c57aa25691ac00bf4439700e6939800bfb079f3c17e8d200cf0e527c998556b00cb47273ecdfca3d00cd737bd324e463800c9ae4cd3c106a2c00cbb91615088f34c00c7c45db969a597c00c9a8111dc8868d400c55a7cb509d4c7200c5ea788cceb66ff00bff2ba3ddd24b3b00bd76776d5b8534200b5b827bd6c7a672⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,93804,0xc3ebddb451f3b7800c3faca1676dddb40000000000000000000c1397f19627a91400c16bfea6dc7d4df0000000000000000000b9c2aa7fb49a4f400bbb31dced8e477900cbfb9c44e5dab3700c78b80f4c6b567c00cb519dcda15bd6200c5fa364ec8d8bf700c9849a21c4b164100c5029757528e78b00c76f8f2816750da00c18dab84ab60e4200c3c57cfa7e0215600bd35071bc86c6b800bb85bd241e4802000b32560b3106e33d0000000000000000000c3f75d4160d593d00c50327e6718bf870000000000000000000c1436ca0939786900c175ff47a8f4a9d0000000000000000000b9e1bbc8d28858a00bbc75e5f2fe812a00cf233359964c42400c7937cba597c87800cd835c45c57a16300c7024864e673efa00cbbddbb76e6467200c5085c4bdb9bbf500c9a5b707c6841ca00c197b8443cc0bb600c70426fe43217a100bd3f5022991f4b000bdbf299a489e2e000b3256b1b27af5e2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94809,0xc123f099501052a000000000000000000000000000000000000bd96db0c9f9cbea000000000000000000000000000000000000b7757550a9cc97100c9298b2018fcbed00c3cd9a82fd4958f00c7885477b2b521100c3251f90307ea3c00c5c1919ae33468300c12ac751719816600c3ac038ce13e89200bdcb0f3561dc6bc00c10f57f7241ed8a00b946508d0be6b9d00b7ca8fd0808022c00af2a5dc5c1b01f4000000000000000000000000000000000000c1320c9154c3ae5000000000000000000000000000000000000bdb180f69fab6a7000000000000000000000000000000000000b7afe31347fd93700cb556217bbab3bc00c3e029143af010500c9c222a9b591c1300c33177e79f52d8500c901e76376af24800c138fbb2ca413d800c5eb13b2cb0e77e00bde64421a1a92dd00c33752b515f944100b967a7ae99e83be00bb071018807781f00af82d916d3b6c1a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨924,95112,0xc78b46b17e1cd1300c11c37f674af7c700c703c16d7a54da800bf6963b6963886900c5282e8c95b809800bd7174e50a46b7600c3163289d47e52400bb17641fbb835ff00bf516b455001a9e00b56b74ac3e7a15600b710d4d6d93b6a700ab87ba7af7f3664⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨519,100847,0xb9cd384131361be00b9dc4038a8ba74600b9e61f74ad6431d00b7137773bff2c3000b73ed35453e105900b75787e356210a46eaf658331777725500b16da99abba6a4000b1e3877608967a700c33e2301d96ab6200bdafb2769e6e57300c18a1fad6c2718d00bd016ece0ed460800bfa7279d6e81bbe00b9ecd93e615821f00bd7553a1e0729ac00b7673539e4f4c9200b9a71b084d3fcea00b315d50e650ce8500b1954785b4653ff00a91a4481157cb4e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101740,0xb71685cff11c14300b71eb8ff171c2830000000000000000000b360f752aefd14500b393f95a8440aa90000000000000000000ad0de8eadd4431700adeffaf04b7669800bf800158a4ead4900bb005a4b6cde90d00bdd883a1c7b41e300b9303851f37e08d00bbfba89df7e67bf00b7246f60d2b902900b9c992d0df686af00b3b5ee4e697479d00b7197084b4e67cf00af5cf2d2c40c96000adfef910d0cf93100a5525a80edb98f2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨354,101780,0xb35b642ce13c506000000000000000000000000000000000000afdb8f213e4517a000000000000000000000000000000000000a9b9b8be0894f6400bbd06ebcefbd49e00b733bbaed8676ce00bb1e271ee45a33a00b56e4f34a7f0cdf00b93549f4837399200b3630969ac45cfe00b7199363a75562b00b10911801ba280a00b35cf2d4072d3df00ab75d604e64945b00ab2d64ad116b6d500a16e446c815f70d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,101970,0xb91d7a65368ba9e00b376d4871e87d0f00b75ed0d437ed06b00b1bcae4aa6bcda500b578c536ec3f1e900afaa945e0d2673100b350282b581953a00ad2f31a897dc44100af8872ab3144ad000a763ff79c67557d00a74a0b07a21d838009d617ea5036c49a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,103115,0xabd270459cad7fb00abe18895804e0c000abeb728dba7151b00a90dd91f1a5225300a938b8bda306f9a00a951267fb773ac56ea13e62a9e1a3be800a35639fb6a1bbdf00a3c46d9d2a6d26200b56084e040adcc800afc80594667573900b3ab23de4ab8eef00af0a07eea1598fa00b1c090941756ff100abf233a7c47d86900af81e68c11d114000a960a6e8d831e0500aba4f3fb68fd7f000a503efaf0744ae200a37f80f0c95fa09009b0189c47b7e3d7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,104034,0xa918d6f3bb3093a00a9211cb3a21b8330000000000000000000a5594820abe36b500a58b83f507bcb2b00000000000000000009f0784d6fc12fbb009fdae4d7dce7d2000b1a7a85892b0aee00ad0f1ecdb39e1d000affdb59d7d52b0f00ab3a7862797d59500af0b5fb7cb84c5600a926dfde6c9f1ec00abd5534bf3ecc7400a5acf695ae81ecb00a917b013db8006200a14bdf516c62dc100a1027c2df97389900974c3215ed71406⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104093,0xa55db64d62c20aa000000000000000000000000000000000000a1d3807ded927f70000000000000000000000000000000000009bb84fe99a93bb800adfe88cbdf4e37500a944a4883eb86af00ad3388ff626809e00a779b09175b86da00ab44b980921a90800a5656c42751395a00a920a14a416564f00a30490fe55e51ee00a55ddbc04855fc6009d6c3d192045e0c009d384cbc6d57761009372a15314b37c2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104178,0xab388fe1793543800a58a5a135c5ad3400a9780b64f7a6b1500a3ca0735abd14c300a78b86638c7c53500a1ae791ee3a24e200a55a2ef7ed07627009f2cfe3c259929300a18f5bfe99de3520099668cb937a797e00995c963fc03869d008f55091c24d895e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104823,0x9dcaaf84c66c041009dd944d3d44d00d009de30040048eb08009b057bb4ec43333009b2e88ffc025dde009b45be1e7faf2080091a79ab4b1bf7ec0095387ba50df747e00959ffbefe52c66200a7716daf37c901100a1d02c34ff7230300a5b797c6bfd253800a109ddec60f7b5d00a3c58cbca366e1a009de97225ed7d22f00a17f6a49ae31cee009b5453d3036d1c3009d9a732c333d6250095e1a116b7539da0093cb487b1348f0700875ae362d365e8d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105445,0x99fc72a2d831f8d009b062d16de4cf2700000000000000000009726f36674dd8a5009756dde3d15381900000000000000000008d69dbf446ed8ed00914360a1085ceb400a39943e98977dbd009f002aaa9156f7600a1e45e470b2d5ac009d240de39a7f5d3009ff26a198c9579d009b0ba307f829e8a009da9f82dd55791b0097764b1ea3e0cc10099de8adb4a6d1730091f440ce04f8e23008be71d6d9bd7f83007f901733f92f372⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105663,0x971b7eab810ff5c00000000000000000000000000000000000093542689abcca030000000000000000000000000000000000008969f753a7c1cb7009fc1016fc775207009b18c6f0ac4c9aa009f090a560c922eb00993f46ab9bcdc23009d0fa56725c930700972274f1b58cb2c0099cb4458f553bbd0093853c31f3a1b510095ed76c4375fe4c008d798f9cf987253008372e22ad53accc00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106434,0x9be5bac0399109a00972ed00e6f601b9009b1ba48ed07366c009553972d64654d200991c1a97647898800932a21db74707730095c68fd7e685cf6008f610840cfc267100919d6f3f21063950085a4aba744daf600000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108754,0x8deb4a1b77b644c008f036dd6482fe87008f0b3bd87c048ea008962b679ec0a55c0089dafee6107a919008b0b1b4af4b0c47007d03e626cd9a72400813dd145d2e2d6a0081b31569d2f06690097f6cdfcdf7c87e00933699a8f22226b00971d163efc7e00300914fb392ef4de8300950daa230090f38008f108d3f88360aa009180e4421a23419008b1dcfdf6b24b3c008be9ccb2fd79db20081f86920c4e31c80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111962,0x89aa9402d2263230089c1dd6c62716e900000000000000000008516a4a85a4785600858514554b4d2db0000000000000000000778788affc8283c007d47b933e0292270093df3b81254b18a008f245a588879273009306f5e901730cf008d30606a29234e0008fdc023d3d387f80089d14b757d5066d008d45c6c7155240d0085c9113b659a1ae0087be163c73c358b007f0410f61993b570000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114577,0x856f88ef7f24d9000000000000000000000000000000000000081036790911df290000000000000000000000000000000000007393bcd0df85877008faaa443d0a2519008b01a7fd8ab52b1008dc8f117d9f07810089052c669d3bcba008b91a2434cd4d460085805fc6cce9dfd00890c8212c3211ad0081621f0a3653f9d008385d3fbeebdb9b007987c92e00122250000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116548,0x8b69e70ae00f43c0085b1d5261574c0d00897c6a1c722a10d0083ae8700b106ff2008745bb2ad64dd58008131060a5c16f6c0083a2c0fe062d3a6007be4b43997f31d3007f23bcd05185034006fe2a8b35b44acc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 32212151966911488132007307432957410382058511207629652734682144523

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
