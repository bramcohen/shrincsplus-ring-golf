import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,32⟩
def factors := Factors.ofNum 5113 9213 5750

private def p32 : Recipe := ⟨0,65537,0xd169af936e9bbf100d1215942bee2ff400d369af936e9bbf100d3215942bee2ff400d569af936e9bbf100d5215942bee2ff400d769af936e9bbf100d7215942bee2ff400d969af936e9bbf100d9215942bee2ff400db69af936e9bbf100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨416,65538,0xd7a4c5ea9ba4e4500d7a60d8fc009dff00d7a6e4bfdba872200d7da3b29de7468500d7e475c4b5c64e200d7ea49d04fb1ac400d725c99598c09d900d7784d5b448470200d7a5164ec5b6ece00db1362c6a875b2800d709c50e21eb7fd00db627ba63b5df5a00d754e2dfb9a294900dbbe1e4ffd1861900d7a7775b0459a7100dd0d818b8a8df3800d7edfc9cb74f68b00dd25a31ae2edd8a00d7c07ef4084123c00dba176efe4bd33c00cfc46a6811b27f400d7a596e54099b9900d7a6de8a64feb5200d7a7b5ba809d47600d7db3f054c161b500d7e579a0236801400d7eb4dabbd535f400d726f4eff77e35a00d77978b5a34208300d7a641a9247484f00d9526d7cd66163f00d70a3e79d8cdd5300d9b3f95daaee30400d7558423daca69400db129776f5b462900d7a84855a94e7c500db4c015e43e616200d7ef007824f11bc00db67af62a7ad9aa00d7c1aa4e66febbc00d9d93001973764400cfd698876a9d863⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨561,65538,0xd79d3002e2523de00d79fbe00703574f0000000000000000000d73e7e191fde37800d749b409830d2c50000000000000000000d32c3cad30973bb00d3d445f20d58d9b00dbe1b2c24141dd600d7b4427a8685a7700dbefbf34d0a390f00d7bc75e47fe1d6300dbe322e3265130900d7a17ceecd5cfd600dbaab1e9f83bb1800d750e930884bb1a00db20b1edb3edbba00d526dea4518804b00d3f9f451d949f7100cbb2bf78f27b5b10000000000000000000d79eedf35abe45500d7a17d26325f0f90000000000000000000d73feaeb49cf78c00d74b2610fac337e0000000000000000000d32e13c64775cdc00d3d6793fd47747700db2c01389170f6c00d7b5f1eb455567700db356404991b13c00d7be3e0fab3f62a00db2e30867c37d6600d7a33ce746ca43600db0bbcb4d9384f400d7525e861119a8200d96a180b1d7c8fa00d5281482571cecc00d32dd8d7267fa1300cb5e8b6313785fc⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨311,71892,0xd5d25bd1fa26860000000000000000000000000000000000000d512837e50c99c7000000000000000000000000000000000000cfa82d39f76cc3b00db9cb337682c33900d76478ef437eb0200db6c8108cc900ab00d734f3df977f21900db276c72ef03f5100d5d61ef5c14e1b300d99f969ba2c26fd00d51ea3aeaefe02900d79db82c87b0ac400d14f2ec4522638a00cffbb0a1ee4776500c72f27fbf3b2ff7000000000000000000000000000000000000d5d49b6157f086f000000000000000000000000000000000000d51313ec373762d000000000000000000000000000000000000cf9ba375796bd8700db03765b9771bb400d7667fe260b6b9b00d9cbfb414debbf200d736a666238c18300d9761049a373e5300d5d86245d801c6e00d9086d6211299ad00d51f3f42d72f9ec00d707fa9b28f9cbc00d1494a4d93e094c00cf35add60e4ceeb00c7115c8f275a669⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,79365,0xd92132489be4dfe00d57e42baa2ca8eb00d7cdcedebe697ab00d527a8d19b460d000d74ac585bd5185900d3827f7e2f236f000d5912ca7ed9ecca00d181583ebc9519700d34314eefff7d7d00cd2480ad692568e00c9fefdfe797efd400c1b7ca184eb3753⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨512,85239,0xcfec96e5b66c98200cffa441e136487c00d1019fcf331926b00cd59bfe3c1c1ad100cd903d5d54ad2bd00cdaf4995c68a2ab3ec53193ef469b61700c7dd9463193046600c9495609980f69f00d7846fe67b3798100d33aa69a251688300d71d4acfc45263300d1bf97ac6a9945600d5701f27cd825d900d104af20748d5cb00d384eeb0a7d6f7e00cdc2fd3da3357d500cffc76bbabee2bd00c980c04b7ceff6500c741f6ea18b130b00bde039c1d600c2b00cfed42b07cce16500cffaefe8d9c605e00d101f5b49649e5c00cd5a7036194bc4900cd90edafac3743500cdaff9e81e144253ec5369c83c3b9ffb00c7df2d7eaf205d100c94a2297630775400d5ee35da157361a00d33b00c3f45e26400d56d082bda69f0700d1c01c60bfd597000d3d94dd384cc8d100d1050505d7be1bd00d1f8af4ac5095d200cdc3ad8ffabf94d00cf505a61e66008700c9818cd947e801c00c5a1c67001f132400bde2a622884353b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨611,89487,0xcd33285984e160600cd3b763f7740b9b0000000000000000000c9ab1c46de5bc2300c9eb2daa6189a5d0000000000000000000c1c04c1d53ec66400c52038125f8059600d5115d7400ddbb500cfb26215f15575e00d37e16852ea2fad00cf253f8efa8019400d1d30a89b307be200cd413bed1e606fe00cfd9413e22750a400cb0aea50467a92e00cd3c2eaf71bf41000c5b364f031ccf4600c371843dd4e49c400bb0ced4c49608880000000000000000000cd33f61a6bb842d00cd3c45fcded98f00000000000000000000c9ac6c4621fc08400c9ec8bcc685e1980000000000000000000c1c44bd1bf30f4c00c5212cb73b89c2200d35cff631bab9e100cfb366e538b0b7300d1eab46d738659e00cf25f461842ea1f00d12d3432c83c3a400cd420d04f686ddb00cf33831ae5373f200cb0b9ddd750549a00cb9fc76670af15200c5b4802479b878700c1e5d9aa1495fb300bb0c265eb6d83b5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨650,91865,0xc976bfdd4927e5e000000000000000000000000000000000000c70e030ae9226c9000000000000000000000000000000000000bf6390253f8751b00d15cdc84c7162fe00cd123a8c1e9d38e00cfdb2051f22535c00cb6882a8a0266b700cf1a799f06aeac400c97ee3349716a1800cd16a5b9d747fbe00c72fdff83229d1800c966dc7255c93c900c18da60461d762100bf9767c464f839000b5e950a2368ef9f000000000000000000000000000000000000c9781c8aa1d73a7000000000000000000000000000000000000c70f05210ac9ef9000000000000000000000000000000000000bf6573a81a6da3500cfbe35b6229b8e500cd1332bdf08987900cf31ad98f54354e00cb69cb2220d478d00cd6cf249176fc5f00c98043e9ca4d01900cb6a8d25183c7e300c730efad4f8171800c7d81545df5ece700c18ebb49a1b3d9900bf0d3ea2caddd8d00b5e75464071be61⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨707,93461,0xcd0dd8bd75906c300c94a70e4480557700cb6ac3a51468b7300c7a91bc08de171600c9a55a3a765672b00c5b306010c4aace00c78f82214cb792d00c33b05109f4b18b00c3d32e4bf51f85600bd1088253446d8900b9f9d2656f8551900b1495da5827b5a3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨510,95430,0xc1a8c651e5b89cb00c1b82b1fb00f29900c1c24754bf5997400bdcbcba6a54d81a00bf127189f08ee1b00bf2bd33817d62683eb55143a5c5eab2d00b7d0e4f02c0780d00b93ccfb14858e7b00c9e67e234c8be2b00c5786d85748b0fe00c93cb0624918e3a00c3d5be825cd66fc00c75f4246a55b3c100c1c92aa8c92d1c700c5340825dfbdb4a00bf3bee69fdb296e00c12e12521b25b1100b970715f7c548f200b73ef2954bfd5fa00adb64ff6bf6796200c1af845d182284900c1bee92ae27911800c1c9055ff1c37f200bdd6f616415d8c500bf1806c1be96e6e00bf31686fe5de2bc3eb585e60f2cf8a2b00b7e196fe58b777200b94528b85eb0e2e00cd245bdd868830a00c57d2abbb60d42900cb7ca13f213b1a300c3dbdc35726f53a00c9a62df848de17a00c1cfe8b3fb9704700c772398b055a51f00bf4183a1cbba9c200c36b0fa50f00dd700b978ca6692ac8a500b97f582fd0c517e00add00e04f445fe2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨772,97150,0xbdbd2ee19b026b800bdcce0e973962900000000000000000000b9f12ae21db3b4300bb28baea33da6420000000000000000000b1eb8dccd00f46500b520116c9c5bc1a00c7069a33c2ce05000c1935656335f22900c54fe580f02986700bfee28ea6c0cb7600c36e6883cc0257300bdd7d45e0bf748400c1424f52b898bbb00bb48ea25e91682d00bd5f3ccbadc750b00b5ab129202bb21800b373e703b53f55900ab017c478de35e20000000000000000000bdcc72abfa216bf00bddc4c9df8269ac0000000000000000000bb055860ea194a300bb35f06ed17f9ff000000000000000003eb346bbef0299ca500b539add86e9bac100c93b9f761632fdc00c19e35d3f1744e300c793b72768a6e8a00bffc4dbb636d39200c5b8633de84310300bde75b441e82d5800c38362b6bc3e12300bb5668600b2769e00bfa627620d6d7ea00b5c641d7250174400b5befdb844e78f100ab38868218ab9fa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨896,97817,0xb9defb984e84f72000000000000000000000000000000000000b7276308c3c766f000000000000000000000000000000000000af80cddceb712a500c313ae43c6d62af00bda631bf9fc8c2500c15ecaaae96b98600bd018d654fbade900bf7e497b67590c000b9ec3b439b0f92000bd53b9f990d121d00b756998943a0cd400b980ed62520beb500b191ef9908a551d00af9c597a6fc8fb600a5e672fd46c6def000000000000000000000000000000000000b9fa170610566e4000000000000000000000000000000000000b73f21ab7288576000000000000000000000000000000000000affe154f60f3ee100c54b5783160b88d00bdb8f082a41c32c00c3a59e364b6c81a00bd0de218fe5cd9700c1cb78f181c6d6700bb03d20ec378ce100bf985196243e5b500b76f50a287e4d0700bbcea5501bfcb3700b1c76e6b7700fd800b1ef9acb583adfb00a73da8633c782f7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1104,97988,0xc1598ea3391e32100b9d53206520181100bfb6dc8d9ffd10d00b91f48011a7000c00bddc659660d931a00b713ed41e97aad900bba16cd19cf4d4f00b377897871885a500b7c16515197e93b00ad86c2bbabb93b800add0f3b7f4181fb00a3129ed4cd77734⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨661,116185,0xb3d89f382cd484a00b3eb9d34244f37400b3f8166a763f39900afb5daa5323346e00b1044cf4607e53c00b11bdfec070c6e23ea738ebaf588149000a99d407c5fc0b2400ab1a1fd1df318db00bf0aafd5f7d6ad400b93d4943cae89dc00bd1d6ae93a1bd3c00b74475c87a4cbfb00bb02980336aa1c600b5004af7086706300b777b7164e2f97400b12ad57ef20dd3d00b34706cb9ec767d00ab4854752d92f6500a9469979df45d47009f496f2c1f65b08⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,114148,0xafe408d5c3739fb00aff6358a61c78880000000000000000000abe0704ded3f59800ad1d5ebf40b02830000000000000000000a3aa587cb7b37c500a5f288b2a6e053d00bb008f8ef24a50900b52ecf97213083400b917a5b588f062400b33bfa27b6ba38d00b7042982193085500b10174695b675c300b38c682db2b321b00ad3b8995cef1c3100af83485a647491700a775669e71222a000a5618fd7ae93c37009b6cf3e8e82fab4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,112733,0xad04a35d0b3e29f000000000000000000000000000000000000a91e5b82f4a77c4000000000000000000000000000000000000a140d424ebeae0900b700ff6938e22e700b12ebe60d54112e00b51c2728538111900af412f56e59b73600b30de16aaca04c200ad0c0f9b5a7fc1300afa5f856308c79200a94afe7ff8833b700aba9664840e01a700a3557d70bc913ec00a17fca19fe2497900974d01f137dbcbc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,112087,0xb30b2f30967d69200ad3906977b7555d00b128dff7eed706300ab4da9b101f362000af1a87e1f0841c200a915e02500da70200abb3543bef2891b00a5439ee25868b9500a79a91df9ae15f0009dde092ba749e20009d642b20d46a2940091e05876c251668⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,112918,0xa500fdba1605f4400a50ad2f462802e700a5114832a326c52009fd3925f59916d100a1178c4020bd48100a1319f55944f6133e971d27390fd1d38009992cfeb3d582dd009b136551bdf0b4200af1954db951323b00a945b50392381ac00ad3511cf1ab29cc00a7561b8385146b200ab1f7bf26c2d92a00a515ae8a92e488a00a7a6a0b1c9692c800a1422b1a6596d8100a35f9a604018684009b40ad96d43242500993254aa889988d008f35f1dda04521b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,113986,0xa1079eff4d56dc400a11150ac8d4b24800000000000000000009bf4793d524757c009d2b81960434dcc000000000000000000093a1fcb976e55770095eb9012ab1d64f00ab22224edc9058c00a54be8a3a64749200a93c1e1f5c58c5600a35a01c7780bc2c00a725040ecde204800a1181594a9c88e800a3b6a38477434c3009d4c72a99da4a50009f97d807ffe982000976f3aa53627a67009568e2a66d21779008b64b6cd36b9a93⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,114270,0x9d18ac8c340413c0000000000000000000000000000000000009926e901c0495f00000000000000000000000000000000000009140596b32a899400a72ac0fa3ba29eb00a15323118f26eb600a545507bbd6430e009f61ea2be69706800a32f063808ced8b009d20ada0436d965009fcc6cfbbce1fc100995703714325728009bbd171c878f37c0093534805b3874c100918dba59b0f9efe00874bad63a57e96a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,114421,0xa33711abdd63890009d5e62bdcae7a4000a152327b6212f29009b6d0fb73105087009f39f503f8308ab009927c961db7a1b5009bd5d6918213e0300954c8bae9e4ddf70097ad9f48e9bb2b7008de1cb11d741ffa008d7598a26bbfe080081e65e2715b2c9d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,115477,0x950f6f2b96f7e70009519e6a6c7fa2e4009520c67546daba1008fe299b011af0ec00912052fe26f5ad900913b1e2a71335523e8728a822c968e6200899aab85a479d19008b17e80091a27d1009f44e0ca6d63bfc009969a7bf23b02b9009d5cd3bef589a4800977304945d7bf92009b3c97a5dc129e400952575670f66b3c0097c5b775d20650d00914c1ec042f4543009371a1d3cc9a1d5008b458b638307aa7008946bcbd75c95e2007f42f574d810a92⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨239,116448,0x9116176d84679ae0091205c816bd2af600000000000000000008d037f72d236697008d3636283394585000000000000000000083b8ba6ba96f5e70085fa326ff09ef0e009b4c06cb0c7650900956dc1b9c20e1aa0099621d7848466b500937526f6557d35500974131ef3d10552009127888d887a56c0093d6f169d426266008d581db30adfaf1008fae8d40e07a0af008777f168d493837008585f851ba84adf007b773453339f889⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,116519,0x8d2897db51812a0000000000000000000000000000000000000893356ddb36dedf000000000000000000000000000000000000815378090ada444009753dc91daae24a009174274925e92d700956b04cd32e3853008f7cfb170e1cc2d00934bd065099f441008d310dda19cdf2c008fef6f5e13edf5e008964f35e928b8eb008bd8750b769ab7400835fc109adcf1010081aff85a6059116007760733587ff3ef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116468,0x9360ebb6ab54515008d8015b69d76c090091791574e23def0008b8959b8305fba1008f584865ce678a5008939af82a255c4d008bfba937639f2e800855ca0d82f512820087cbc9b46d2fff4007dffe50fa8135d5007d89aabf343a7770071fc6ecc1027cf4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117102,0x8525287ab7c7cc500852fc8f09ed583a008536e07043b1ba4008109acea86304740081393968ecd334c0081541ac5aa3122e007765efa3c1da7730079d9e6b5be88e33007b36d57cec6bee1008f6d64aecfd984200898cc30aec86ee2008d831249cf732cb008791ae38456bd57008b5b8fa2678d16c00853b92b7f4790350087ee7160d5ca726008164ff5fada57ba0083967bae98f4093007b65b1b09e68e680079563dbb1e3512d006f62c03b4b9d6cf⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117421,0x8127f84c3416552008132a406a516b7f00000000000000000007d159ce577dcb02007d4a46985fe8131000000000000000000073748d3b2a5a5a80077075d9ec322902008b6b671edf327cd00858982b923b8353008980103e8205a7500838df695fa0464100875a1241b8d0e15008139fda057413a90083f8f38d498fc06007d6ce4c0ef0403d007fcce8848e8c16e00778824470b8ab1f0073f9a6a33349e1c006545bd402426bb5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117117,0x7d2ee492468883d0000000000000000000000000000000000007932628a96de89b0000000000000000000000000000000000006f81f0f6dbef2490087642fd9ed19a84008181a352aff384e008579c8c257db7fe007f87f7a31b057a4008356ea1d842bc56007d3790ec072a099007ffaae83e4dbb8e00796619cbd23680b007bd5071b04f4a5700733730081cffdc3006b152fe3c889d61005d0d670e6e0a672⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117041,0x835e8f87df93857007d7ba36e577dda40081736f69b20effe007b80fb39d2df5b6007f4eb25afe5e0a800792d67233aef775007be0099b7dbf2c800753bae24019808400778d444a24ee3ce006bc1c7f48a733d400611bbcc1abb6e4a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118423,0x73e2178fcdfe1550073fdf68d81f3394007506df3433c0792006f4b93832be21bc006fb721fe1d08476006fec15bbc74b81b006315e256d757718006753cf80ab25e850067d1310c47159e5007f5338f0424df9100796d8174e8080e0007d6107d4563afdf007769f52390edc7b007b318e5821a10f200750c3f8aa38ed6e007791ce570c65ca3007106c4cc7c6b4af0071f6a517e2ad37500690da87499a7aba0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120627,0x6fa5b0ef45013c2006fbcda47877a65100000000000000000006b12d4ac5254354006b76c937df370fb00000000000000000005da2a0d37c4d78100635e66eb7699320007b377492462a82a00754ce822f14324100793d917705024900073421fe6d03756000770bc7479448089006fcc313c942aefb00735a4c1c8eb486c006bb457449bd05ba006ddaff810202fe8006516101c867a03c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122293,0x6b74438ad6ded08000000000000000000000000000000000000670af08ccfb32e500000000000000000000000000000000000059afad2539c799c007712705ed7ad80600712394a85e7c31f007513ede504ade4f006f15ed54a244fbf0071ca361eeb93237006b84f7645c0e6b3006f2618a0c9750c8006761dce1af168500069aca0eddb87a64005fa2e5c7ff9c0760000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123530,0x71d64c0cc7ea75d006bf17482fcc6c69006fd3892548336a20069d40d504d6e23d006d7dab0a3f2b0ad00673ef47fec744e40069db1c9b2dbe8b60061fed432a405d33006547fb9a1b4100f0057020792bb01ca20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 161855286777507314883265131236022083686775473763235442014169

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
