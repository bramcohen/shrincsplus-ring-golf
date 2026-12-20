import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,62,27⟩
def factors := Factors.ofNum 4275 5201 4442

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨53,65538,0xd5d113f993c0dc100d5d1d25d082cf5a0000000000000000000d72cdf39a0b30ab00d72f7345a5a9c3d0000000000000000000d74e2def000b72b00d761fdc47cd1b5c00d90ee8862218fca00d50743767a37bd700d96998ff6bf10d800d55f89351c4f49800d9e21fb2c6f76de00d5d25412e56318c00db408a8e7ea887500d731161d3b4797e00dba24019ff34e9800d76e1dc5a8eb45e00dbbdceb27bcd8c400d1e462f514d827c0000000000000000000d722cae24d98a3800d72343c2621ae520000000000000000000d777f72c5b67c8d00d77b3d48de755130000000000000000000d7a01947eec14ff00d7b9415ef380cf700d5774c464871f0300d5496aa703b1df300d5f4e3937db759500d5b7c412be24fb400d74dc737b7ca9b500d723961c60b4ac300d7bb3b3ee06c12a00d77d511ebce009600d91f41490d0e7c000d7c8a6c2709005100d91e7e6469cab7300d306e56a8f701bc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨67,65538,0xd7328a402356405000000000000000000000000000000000000d7127668f7f036c000000000000000000000000000000000000d50ce672d5236f800db3064654567f9f00d717cfb90720c1f00db4ae42410d3ff100d72e3603d8395cf00db59d0f7827d6e900d7337e2d0d1146d00db4f542c06a428200d716c07c90f6d6800db07fb4261ee4c100d537932114e521e00d7208a537f3768c00cf515cba81ec4e2000000000000000000000000000000000000d77f48ff21ca3df000000000000000000000000000000000000d756beea44e0433000000000000000000000000000000000000d54c56ec15267f000d7aac18f7bfbea400d75e22ec8d7972700d7d08836684e82800d77a14858753ed000d7e63c5a7d86e0100d7807eba255348e00d7d89c6c2db38da00d75c3139c75f3c500d7736362878d18e00d58286d016fb62800d3823bca2e972f600cf975d9d7499671⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,68956,0xd7c2b3b5a5105c800d75f4080eed95f600d7a2f7f4b1f2b1b00d740bb86a236d5300d76b1a61331669f00d7074f7ed7c038e00d719518f885b60c00d56ad60d52f123800d54d624aef0c8f700d3244a78f18813400cfec6b5bec3012000cb52a1d9066c3a5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨340,76054,0xd3f7ba3ff1e495a00d50085c48572b9100d503950fb2a168400d1ffb9bc56bc0a400d319843349f7d1200d328222d434e4f500cbbd0a21f4b27ef00cf15f7ab9b6aed200cf7072bc17db75000db09ba88c5bcf2800d5c15edb0fdba9a00d9bb1801f1f629600d56f01a8ffe5d5800d951e556ef2ceee00d505aab6cb802db00d7c1b70f7ee20f700d33168b36d76dec00d5b62eb3924cca400cfa7d2b911cf6a600cf7515e9493053500c5f506e0bc6c22400d3f48466899977600d3fdd5afa29a53d00d501fa22fe7bd9100d1fb838bc8abec300d317691b02efc2200d3260714fc4640500cbace9099612c6300cf11ef6583c2fef00cf6c6a76003386d00d77ab235db5244100d5bed38c633766300d73cf212592f2d100d56ce581e2fcc5900d5e4dc650e3ff1700d5040fca175a9e900d5442c53be40af500d32f4d9b266ecfd00d33d1ab377d6cc700cfa3ca72fa277c300cbf8ff5dc6a258700c5db3545f6f36be⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,81104,0xd1ac18124e8fbac00d1b3b21482863110000000000000000000cf932a2ebeaaaa900cfb8ca52a9a03700000000000000000000c965edc4018552e00cb71e695054378000d90c0e2ce7da52200d3ba9b8e707075600d7a23bba5651e2a00d3512dcc47043a200d7279e970ddeb5e00d1b8f3db3b0b31300d56a182382d51cb00cfd19b37976f36400d33e1645c586a3e00cd063194db5c58000cb6230566a0cfa800c3354962b9d08750000000000000000000d1a5dffdb205da700d1ad707f3b7d9ae0000000000000000000cf8b2670a9ea82a00cfb09b5c644b4b50000000000000000000c948ad989caa9bd00cb62088a1b90dac00d57fb5e245f73db00d3b54867681c9eb00d52ca14965d182300d34ce8f528f35d000d3aa42df6abd34400d1b2abcc9817e1900d3064e3e20719a200cfc950d461f405700cfcedae630ade8e00cbfbc28706fd8c600c7f26c8fdc7108c00c3012ce1d4eaf4a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,84660,0xcf481a2c5fcdff0000000000000000000000000000000000000cd2710cddb83780000000000000000000000000000000000000c734a9ab11f5c5900d5cd3f9d747694100d176ab85514274100d557fc22e08dca100d1100134a5b248f00d3cbe3b39a35d5300cf4cfbff31500ca00d3064028525982300cd3ed3d0f12552e00cf9bb9d789f865900c916ea0113d718e00c7b445d67e6080700bf3e598de0bb82a000000000000000000000000000000000000cf3f74495b056ec000000000000000000000000000000000000cd1c4019527055e000000000000000000000000000000000000c71118a05fa4c7d00d34b1a434f687e800d16f01289822fdf00d1f034dd80958b800d109f2b37e5c0c000d14ccfe213af83e00cf4447ae5e84f5900cf7db5448b8670300cd33bf6824cde0800cd2d7cbe9c7239100c9030d36ddc043b00c534ef68494305e00bf004c94d155743⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨438,87718,0xcffd738911a794b00cf12878366d75d600cf6fa7740075c4500cd7cb5b7173f84c00cdd4994f629973200cbb1b88287b96a100cbf3b935a447a0900c96dfcabe547e8e00c95bb859110531a00c3b6d6b77e01c4400c161472134b23ec00b9a8c4e6268949b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,90804,0xc7ef5965f8ab9e900c7feb266b1b1e2500c904636dcd3065a00c53a452a907b30d00c56e05e46b4c23a00c58b82d5e8e45f27abd603786197688900bf9e3af744b609a00c11309b9855341f00cfd8ad01206e6fb00cb753cd7f7e1cc400cf45109c8736ffc00c9eef5e8e0f92ed00cd8412f31d6b02b00c907d273ed2765e00cb777ad342366ed00c59e391fd3baca000c7b8137d6a5957f00c13c9b792db4a6100bf7c3f0b524dddc00b7388196f7b057c00c7f09318f0d970800c7ffec19a9dfb4400c905004749474ea00c53b62ed8460b9400c56f23a75f31ac200c58ca098dcc9e797abd66bfbaf2db16500bfa06149ace413700c1141ce2b96a46d00cf30c7c5bc50ac800cb760412ace5f8100cda5d0025f3dce900c9f001e57c0860500cbfa3336757fbbe00c9086f4d693e4ed00c9eee0094fd4eb100c59f56e2c7a052900c728ff95fe2837e00c13daea261cbab000bdfbaf8245b278300b73b9c7b4e6259e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨371,93166,0xc5288ee8c43cf9100c5313692d1a79980000000000000000000c1885d383e275dc00c1c41515a3013650000000000000000000bb34e30a372872d00bd1ea183f625de900cd28cf91b47c68f00c7cfd87019d0def00cb8e15b5b85c56300c72baa71a106e6600c9cff3ed785d8a800c5373cfdaf81ba900c7bf4c800a69a8400c1ebdfc327f4db900c51df0b934fa99500bd924f49a906a6000bd131723b874f5c00b3b1a1216121e000000000000000000000c52feeefd0087fc00c5389a3a6951c070000000000000000000c195514c93bdb6900c1d12012d6b4b790000000000000000000bb4720b977a58d900bd2c560712abc0400cf50d8d153dcd1100c7d9ec2cd2da7a700cdc3c81363628ae00c7323d5f13234ea00cd0744664c40f4400c53ea31de3f371a00c9fba249afd138b00c1f8f949fe23b8900c7448299b06806b00bda037ab91ee94f00bf38325ac1ee7c900b3ad3ab3a4118b2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨812,94077,0xc16a862b58d2f60000000000000000000000000000000000000bf056ab23c2b9b8000000000000000000000000000000000000b90526beecc1f4f00c965b0d3c38193c00c5165cf351c828f00c7dbfe8a940b15400c36543d5e93ad5500c7146fa39a2daa900c172a26b62ff4a100c50c5b59274c27800bf24d5a2e0339b800c15f71fdb0a9e9400b9b768cccd9cb4300b94eeb3d320139300afc0538571a5fee000000000000000000000000000000000000c17d439fe71d613000000000000000000000000000000000000bf1785316dddd80000000000000000000000000000000000000b92d3ec872e7d0e00cb95f055d3f8a6500c52268feeaea72300cb0e199c1aa999f00c3756e10c613a2500c939b952a391a3700c1857f0fad24c2800c7308e0b85e125400bf374cb4ffb1d3400c38ed9d5f0e654900b9e6653342d7c6600bb7c18684b27f3700b12437788f70eb4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨904,94329,0xc7e40385788b02000c162b93644b62ed00c74128ff836c26c00bfc8217bc514a9400c57359ea4f41f5b00bddb1a4495f30a200c363d4593c3ce5f00bb72c576c24e22a00bfbe6f52a02e9de00b702e7adcc373b700b7949220b5531a200ad36f1959b00da1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨527,99710,0xbb30b93b1a818c100bb3a47cda6fba9900bb408ea4635213c00b77b1ffb7d9e12500b7b43ca4550cd3800b7d4c74b54ac4bf7ab10a00b61665b2700b30b84a6d7c8fbb00b35f2aa0ad2602500c3917f5636633a900bf122d43c1fd8b100c1f7e6008d5a63d00bd4bc7da4a6f5d600c113700bf9fe15d00bb44d55ee3a23c200bdf28294e272c8700b7e96da0a4898c800bb27674542fffed00b3925c28bc17f9200b3350a5b130225100a9c97cdf3341b89⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100610,0xb77d24ddb6302e600b787d629eb725ae0000000000000000000b3f6e7db90bf1b600b51db2fb021cc160000000000000000000ad9b2748a43f54c00af7498f9ab222cf00bff67ea87110a2700bb518ae77ae9a2700bf392073e376a5600b99652eb4ebb52100bd566672b1dc34e00b78f480a3b99c8a00bb3c177d63d945700b5347a267b4099600b793e321cd7fa2c00b102b3eaee004b100af93f4a14f99d8900a718d46c85c3b69⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,100686,0xb3eb25f4b728458000000000000000000000000000000000000b15c38c776a63bc000000000000000000000000000000000000ab5afe2b675046a00bd3b0d25670895c00b7a3ead1de0ba6e00bb89041c3f0094400b5fab469657953b00b9afec81a82acf900b3f566939ec57e300b791ef9b27f6cdf00b18199e2344e16400b5017fb654f242500ad1f1886d2e6d6b00abeec19a03b847000a33ab40436926f7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨437,100943,0xb9912f22bb8301b00b508be64c62111400b7f2b1aca4469a700b33e1c07ca445ba00b71004e74cfc1cf00b1373cccb0968fb00b3efcb62222e90e00adc875481251a8200b12b8b7409a4d5d00a91e0a07fb5f9c900a91acc6b411b216009f3e0817b41bad0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,102123,0xad6098f919f316600ad6b9c6bbfc420a00ad72d82752007b100a9a6da522c6c7f800a9e76619e6de68e00ab06169016f32197aa31333928c0b08800a51bb63d1661f1c00a57441e0066922e00b7004053f5fa2a000b14d18a51d77f1000b539f71abda485000af89849ce73fe6e00b34ee5816189f0e00ad77c5ba07cfbba00b126824d175829a00ab11c1c8050b7ff00ad4e2165c3e2c3700a5aa72a8431f64000a553e75c2cbe01b009be0af5d12183cd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103052,0xa9b68ec9c6d776300a9c2e9bf2ddf57d0000000000000000000a717bc7e4de07e300a73e3708f7f58af00000000000000000009fcbd3e4c3a3bd700a1959d7e73649c600b33e4dd4a82b25900ad9956539df30d800b1832b0bfe959ea00abe0a6f915786c100af9c77edcb8467700a9cb83de1cdcdab00ad71c30036e1ac000a757d09f40ead3200a9c86f546ef791600a3178027b89c1a600a1d30ebcf6fffa600993af580d38949b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨330,103130,0xa719c5ce06f080a000000000000000000000000000000000000a3858d946bd7fb50000000000000000000000000000000000009d8b8c0a5c2f15d00af8cb8baee992de00a9fab0da4c4493700ade31978ff8efb800a92a4d384993bfa00ad02e43d69c7d9000a71fae714a0e39500a9d5aaf5ba4554e00a3af68ecfaa2e0f00a726086878d51f8009f3e90550dfaea0009f257cc5f3e003600956b7ca45bbeab0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103242,0xabf65e48632f76d00a73e1fe451364f400ab315d621de49b800a575d6af0a2312700a945ede26866b1500a366021f26f7fc400a72330add7e0f7300a1022a1db607d4400a35bcf55eeb17be009b495c45db482eb009b555414c27258d00915f65490968bba⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103879,0x9f8a084d42f0691009f96292775482cb009f9e412d2e4f55a009bd14ae3c133e1c009d0bdb5c31dac89009d1fc31cdbd61740093a10bf97e9653d00972606a2f9a7d1a00978519e2c59fba400a931eb7011abe9c00a381d97494c4fcb00a76fdb4ad87cdf900a1bf4b32f9477d300a581478c53223c7009fa39d55a787f5000a34cdb49fe3f4ae009d2c458ba4b3cb8009f72b8b325504c30097c166f159a6a270095dd5502ffc12c9008994d7db5636ec0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104502,0x9bbfce04af854de009bcd5012deef5a70000000000000000000990cc85c737db2a00993684d920747ba00000000000000000008f6e1c46e3c18e900933378f903f770d00a55bdef367b01bc009fb5247c049217f00a39ffd96dc291c1009df83ee2e1f1e2700a1b25264c7af29c009bd694ec7b18d08009f7abd1956d76e0009951e0022669d95009bb76a8e2dc61170093d7369aeeca84e008f1a3180bbd1ccd0081fdb08ef43bdbb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104770,0x97fdc593f618a07000000000000000000000000000000000000953a46c9b900b790000000000000000000000000000000000008b700a64506ae6d00a1874ba6e36f08f009beb2580bb96f9e009fd25fde6c8e7b9009b1a3daf45f0305009de43426de36941009904eac8b84de32009ba03a4c2bf551c0095659984c679eb40097ca09bb4fcb0bf008f678d7034b79100085d87413dccf47400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105660,0x9db0b16cbfbb0d200990e97a6ebe797e009bfd6d868b15c3e0097322eda6b13bdc009b01da9de23f4cd00951064414627e910097a22f195040309009149270670ed13f009383c1d4c8bf9100087abbaec0d8474d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108108,0x8fc7a4c704a5d82008fe0d4ff11eefc8008fef17ffb509f38008b4faaf63f6a67f008bbfd0862ed9a74008bf706c7a9cfa29007f0842b84b2b1f100834326ab0731f750083ba629a6a0cb720099c7ef23f906cfb00951a604ee02f3f600990436cd959da3200933373661ace42d0095f0aad2834e7e1008ff8cfb7c7624ae009366b9e9859c5da008d0cf40f97ba781008dd433fbd4e37530085007014353540e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111418,0x8b9028d071cef21008ba59cc4bb163b90000000000000000000870c9ed191f4d17008774001273cacfe0000000000000000000798e1ac7d83114d007f4d3927d87076d0095b8b0d97aaf05300910d6c382252f980093e64394669dbc0008f1a3ed1d34b3a10091bb86003429ba4008bb3d4972c87f31008f33055321882cd0087b3a6972f952b50089aff829bd9a9ca0081086e3f820e51c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114067,0x875cd33fc965a0f00000000000000000000000000000000000081fbc4ed07da361000000000000000000000000000000000000759a83567e3bfc900918d0d106e2ae3d008be088d1e403245008fab707b1ac92c20089ea04e920249c5008d7aa3eec474fe800876c774692ef057008b004515ec08f47008356f5df19ea3b900857ddb567fdba24007b8e5c5aed724240000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116013,0x8d54c9842f9fafd0087995fae674b504008b68278c78b1401008598da0705f15df008936fae3ac8e6fd0083251f338f9fec8008595144664e9edf007dde87fa140ec8b00812018cdadee4830071eac2482320ae90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 83238798766841541137408323421532711504088507647914770080968233242

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
