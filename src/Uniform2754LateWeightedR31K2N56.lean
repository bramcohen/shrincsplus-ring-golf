import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,31⟩
def factors := Factors.ofNum 4291 5303 4473

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨62,65538,0xd5cd74a7597557100d5ce330acde170b0000000000000000000d72a549869d784e00d72ce8a46ece3e00000000000000000000d74a46431e3494700d75e16189afad7700d90cda185be679300d505458262723af00d966d7fcf85f23000d55cdd97b06e02200d9de63fe29fc81800d5ceb4c0ab1793d00db3ded2830884f000d72e8b7c046c12100db9e3feff852fb800d76a3619c71467900dbb660f5bf70e3800d1a9eb93a5308d00000000000000000000d7269d73b021b6900d72718b2a1a710c0000000000000000000d77caaee80ec0cd00d780017ad0993a20000000000000000000d7a4077c3fe679c00d7bdade035a169200d57bc0d54504f8b00d54dd210b58085d00d5fad29320226b200d5bda14289fd2f400d751b0115af334500d7276caa13f1f4500d7c03b13db0812800d7821fbecd5dc0700d9221037c51ab2000d7cd608fba29c1b00d91eddc567c1d8200d1d537a318564a0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨80,65538,0xd72c2acf8e0ddd9000000000000000000000000000000000000d70b216fa28ee22000000000000000000000000000000000000d3f982b1187294600db2b3794c07504000d713010b4b287df00db44edd7a6e9f6000d728aafa2a6f0e300db52eac65f90faa00d72d1ce8f431fd500db4743852442eca00d70f633cda451c600d9fcd8ebe9f231600d5270fcd93e6ce600d5f04e07d3d51ac00cf12d2df6a6c53d000000000000000000000000000000000000d77f3c522a90424000000000000000000000000000000000000d754a5bba1a5460000000000000000000000000000000000000d53f1672441727100d7abbef00785ea500d75f60a3f42b1fa00d7d1242f54990b200d77af83521f677200d7e5efed4c70f0a00d78075c2ecbda7200d7d663ec92729b600d75a28acc27643200d76d1a3184f454000d575dc65e837dce00d35276dfc0ef6a300cf52cbbb870b5bf⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨197,69130,0xd7bde71763a624f00d75b68d72aed5ed00d79d121683d672a00d73bf02cfdcdacc00d763ea5aa69f75b00d7017101180c77600d710d24f143e3b100d55d410abb8037900d53b578e8fc195000d30bd536a91985b00cf947431552aa7500cb03cda3e2889fa⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,76436,0xd3dd6db6a6201db00d3e689d4eed59da00d3ec858017c3bff00d1d80c5f34c6e7100d304b7aedaee47d00d312c995f85957300cb6dcfac0140d8400cde86bea79b2fb400cf471ece29b23bd00db01833c98adc1f00d5b2acd48be78ad00d9aab7314a58d3700d5607e798f702e900d94251dff8fcf8600d3f099041321ffa00d7a672bef03cb5c00d31bb73963803ca00d58f79a0ae4c48300cf79dc96aba1feb00cf23ba257ba355a00c58b128d264d53200d3dac1bc7a7e94f00d3e3dddac33414e00d3e9d985ec2237300d1d498d6da20c8500d302fdeaad9b38700d3110fd1cb0647d00cb6108a3dddc19c00cde2086668009bf00cf43ed0c20d90c300d77650bd0659ff600d5b0876419e353200d7375ed664b9bcb00d55eb914f39864e00d5d7e66f7f5e8b600d3eded09e78076e00d536cfe4ccfb42f00d319fd75362d2d600d3275b4c5fcf78e00cf76aad4a2c8cf100cb942c0dfdc862400c5790521647df0b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨460,81629,0xd189b935afbcb2900d190fb3b758da590000000000000000000cf694c69933fc4e00cf8cb166d229beb0000000000000000000c92214a779073f200cb3cc4305df4ca400d7f9e03d3dc583c00d3a09c8864421aa00d787a258866651500d33aac54b0fa5af00d711d768565f39700d196009e76bfa6100d54a51aace1a83900cfa40edab9a40c500d31b0958e22d44200cbc858e26beca4e00cb187969a2cfe3b00c1de302bdc5bd950000000000000000000d184b5b2d19464600d18befd00677e3a0000000000000000000cf62f8787a9065800cf863a0b120a4bd0000000000000000000c90bf0f825421e800cb30b6769111ed300d57156fef0912c200d39c3b096b0840600d51f3427de74d3900d3373017e3c9ead00d392e5c44a0c14d00d190efcfb4e375e00d1e86eb602a85ee00cf9d810599e3d3700cfa492d3b96616500cbbbb10104542af00c7964ca5e08364700c19528d30149c06⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨471,85212,0xcf25e5bfb7d7c17000000000000000000000000000000000000cd0249df08e2e2d000000000000000000000000000000000000c5ecfbdb0f9be1f00d5a771ae5ebc7e600d157107f38fb5e300d5396463c9aeb2e00cfedefc5bece02c00d39ea5eb92dee8800cf2a70c8b79469c00d1d2366821f57df00cd182f3b043fa3100cf655cf3601fd4200c7d396785e27c6900c751f1d6c624c7600bddd412238aaac4000000000000000000000000000000000000cf1f24871a5b88d000000000000000000000000000000000000cbf407dfb8ca52b000000000000000000000000000000000000c5b89af6013724100d336128831d39f600d150f04c91e324300d1cd37678cfc1f100cfe457d90af467a00d1322adfabd0e6500cf23a3e19f50c8800cf5a3ebc50c3f2900cd0fb3606fd61da00cd0b30ae0c4059600c7b6339fbec05e000c3ef0aa4450f6a400bd880d8fa2ca3b2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,88249,0xcfd0d3a9e4d5f8300cdebf9b6cc8cc9400cf4d063757adf1600cd52823cf7822fc00cda41b7506275af00cb7cedd6655c34f00cbb95441bacb81b00c93ab03aa76380700c92a6540ec9ded800c35daaa822cfd4d00c10dadca1de64fd00b931954bca6a0c5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨319,91359,0xc7a6ee44174047d00c7b46909aec55b800c7bd4367f429f6000c50394cea5e004c00c530148635862d700c5496f5e8451cb46ebd06ea60797747900bf4277065b183d900bfaeb4ebb2f6e3600cf9e7bbf57663d200cb467704fff7c1200cf1afdaf478348900c9ad60c88102f0300cd4e357d0b38c5d00c7c34b77b31bbad00cb3dd66f1934fe900c559863a06856e800c76616249c2455000bff0f39b8b1f59900bf149eaca42a74e00b5b34612f4bf79a00c7a7f8932c4fb9200c7b57358c3d4cce00c7be4db7093967600c50482ec3b1bab600c53102a3cac1d4200c54a5d7c198d71e6ebd0c1963b8d6d9b00bf44270e79ded0b00bfb064f3d1bd76700cf0e4f157bdb02000cb4722dd459f55f00cd7376c793d99cb00c9ae46893f518e100cbb90f410285b0c00c7c455c6c82b2c300c9a80902b8410da00c55a74579bc115100c5ea69e1cd2324d00bff2a3a3a9e5ecb00bd761e8a12eaa5e00b5b7be1048c8301⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨383,93805,0xc3ebc9251e4f7f800c3fab55154d1cf90000000000000000000c1396acfb4a74cf00c16be97f02f9a6b0000000000000000000b9c26d7618d17d000bbb2e791c144eaa00cbfb8d71523b37200c78b74ec953453500cb5193159037e7e00c5fa255ea7c8ac100c9848bff23ea97d00c5028ce230d2f1200c76f7ec25c7428300c18d95cc0a08cb100c3c55f7603af12d00bd34e8cda114db100bb858306cee805a00b325228ba45e1dd0000000000000000000c3f745a5aea2acf00c5031bfd382badb0000000000000000000c143559dc71b53700c175e764151529b0000000000000000000b9e17bf9496619200bbc72216012eaa200cf232ad82e4870700c7936ea0ee0bcd200cd834ff9658fa4b00c7023e93630a22000cbbdcb7fa37d50500c508504fc9efe3b00c9a5a4378f8365800c1979fce395a28400c704160f578503300bd3f2ec84fa815200bdbee6ecf7b445400b3252d120a766d4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94810,0xc123d8fd6893dbe000000000000000000000000000000000000bd96ab64efbcbb6000000000000000000000000000000000000b7751531ec65bb400c9297a1037ed5af00c3cd7ef090455c300c7883bdd12ead3d00c3250c32db8bb7000c5c1713a95db9b900c12aaf815df7a9000c3abddee945652800bdcadde5f7f12eb00c10f36831b8623500b946103bac9fad200b7c9ec1b352a83000af29bdfd96f5871000000000000000000000000000000000000c131efc2c5dd59e000000000000000000000000000000000000bdb146c4e26c632000000000000000000000000000000000000b7af6a7d50d674200cb554e844baadbf00c3e0070d2f6fa5f00c9c2066f0d8c5d200c331602c6778eb300c901d4d0b7d007600c138dea9bf8346000c5eae88993416a700bde60822d402cc400c3372c533cbc4ed00b967585f122214100bb06b22e6bb3ef500af8230bab3872f3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨927,95114,0xc78b1c544f0577700c11c11c2226b6c200c703a2f7177e8dc00bf692e4cd01ac3900c52806a7a424a0700bd7133a4a06186b00c31604ac549adef00bb172173243d89000bf511c3a24f836400b56ad61af4d728700b71015e0cda0e1500ab86157b2ce8d7f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨522,100857,0xb9ccaab50937d9500b9dbb004e4d4fe300b9e58d8290788da00b712fab57890fdb00b73e4c3d29a209e00b756fae6df48eab6eaf63d581a94208400b16c91d72b04ef200b1e23c464c051b400c33defca273f30400bdaf5a40d10d76800c189d3f6935151400bd013140fae22af00bfa6c314f38dc1800b9ec461c2c6d9a500bd74e02aaac32a900b766a47faed6de300b9a656b58ea308300b3151fba3c31bec00b19322960f4afe000a9185b34d7a874e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨307,101757,0xb715f275faca11f00b71e2380846af950000000000000000000b35fe86a8adde4700b392d98b2ed328a0000000000000000000ad0be45b5338e7e00aded7b85a59a42d00bf7f95608307a9a00b9ffff1e570e61f00bdd7e472502541600b92fb9fd30e02ee00bbfad60bbaa948800b723d866cb5e45c00b9c8a0f2aacd6e100b3b4c3641e7a6cf00b7189ea1413a2d300af5b7bbc9021a9f00adfaaed03d977f100a54e85b306dfc25⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,101808,0xb35a1ffcc53b954000000000000000000000000000000000000afd924ff455d44b000000000000000000000000000000000000a9b47a0319b49da00bbcf706bb20171000b732f2430fdafc500bb1d70a40f3581c00b56d3b0f0e8781700b9345d49184aff200b361c20d53c6d9100b718875bf877fc200b107cf79af43bd300b35b26821af4b9c00ab72c0a87cd8e8a00ab289a121b4438900a1666919d5d02f6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102018,0xb91c4e627bf945f00b3750739cb6136c00b75d2922947c31400b1ba3d8a146dc2000b576a765dfb96e600afa7b7b0ee969fb00b34dcbafc244b1300ad2c6c196db554900af8479b21a195ca00a75d5e9d35e2d4d00a74004fe319a9b6009d51ff3667f1c6d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,103208,0xabcc22aadd11a1b00abdb210d9002ef800abe4f9feac4854800a9085a7dd25201100a932d5c6515193400a94b0a5cd7ecb0e6ea12def5d9d7bbdf00a34a1da6f12268e00a3b6440229190ed00b55dc3b89dc39e900afc3d2fc0fddc9400b3a748691bea9ac00af0737f2bca3ff000b1bbaf2a1a5dda700abebaf7ee00f8d800af7c882f2e0e49200a95a667ec60b4c100ab9c1352dd4dbf700a3f87449f76b0b300a369322591161600099dad6636886b64⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,104210,0xa912c2ca903ad5e00a91af0f0345d87a0000000000000000000a54e66fd28ea01d00a57fef1dd44b12b00000000000000000009deb3acf3f5c67f009fc244c03f4977600b1a260f83c0dc8300ad0b2194837941f00aff6471fa8af13600ab3518a35a7531600af06a5c9c11e6f900a920a3ceddb4b8100abcad038f241c7d00a5a0ec08d50fb4a00a90eda6460a9a5900a13d42b95075ade009fdc92fd98fb46c00972b938d91ebdd0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨334,104367,0xa552d3d99a02401000000000000000000000000000000000000a1bf948344bcd8f0000000000000000000000000000000000009b9465eb258582f00adf506ce7cc738600a93d94510736bfd00ad2cd8fe43726e700a7702987c39946100ab3c3d43467deea00a55a67ea0c4577100a9173e0258f2d1700a1f4274d4a6d85800a54e679ecd4f67e009d54cd673573710009d1c8136bb349ca0093492de96bd9ee6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104553,0xab303e70604c83700a57e53b583a8ce900a96c7c50adfd0e600a3b9f7e1b32b30600a77d19a27f02a7000a19c3f0096feeaa00a54aa3d8143a7b4009f1c55ae0dae0c300a1772f8bc1ee4f000994605a0b6b07b100993514a2a7a561d008f3d441bf8a93d9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,105631,0x9dbf0e6c9ed0ccb009dcda4e45a1e142009dd7399564f81440099f80a20632c247009b2439f9f198dc3009b3b22bce0278a26e932003116d9d21400953767108d0ed2f00959c5333d9792fd00a77352fc20828c400a1cbfc3fcc8c9b900a5b7166948d493b00a105cd2b9f8d0c600a3c1a64023a437a009dddc095fe64fd400a179221bf17edc1009b49ac4e1bd597c009d915c9d3a48d250095da17224a50562009562525306db674008bc1a0af1b0420b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,106468,0x9b0bc7b10be783c009b13bb4d8d7790f00000000000000000009740f5a861eb63700976ffc2b0f2262400000000000000000008fd958885675dd90091aca049db585be00a3ba71b8e3df618009f0f3e23b034e4500a30406c24d1d8c3009d335139035885d00a10a64f842686ef009b19456c2d596d5009dc88ba39602aaf00978f4c988cf5e99009b0969135cee33800932c992ddde48fe0091d6eec6918895e00891e42f4d3f66e7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨308,106463,0x974bd9b00cec78900000000000000000000000000000000000093b050b57f7375a0000000000000000000000000000000000008d88085dc1d207800a108e75c0d30b60009b42ce84a90d6f7009f37fb4215f7da200996f1204a43c564009d41dd3b62e2f180097533a57f05b58d009b175ba5b07fc200093e267c73574e05009749f793fd54383008f469cab41498cb008f1c91d8c8bae3600853f2267bec3a03⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106525,0x9d42698fcad7488009785e35456f6b48009b7b3fa3d2014870095baa8c1a5b4898009985b8c3905d63c0093962974449ab3c00974cdfca888efdf0091148d8b47927d30093757ac90152e1c008b3d86a654ab61f008b376c7b01fdd4600811fa7e540a2eaa⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107200,0x8fc01e81135d60d008fcde0f8f0921ba008fd70fb0ccc2c30008bff399c3c3b325008d2554c2212d631008d3aa777db27b8100851f5038d3fdd2e0087469a3500b672b0087a242e821cf25b0099857ec0696b81d0093d5ce7a3d4cb940097c60ed735bc36d009307ac9e5d7c2140095cb8588d0ee50d008fdd2468eb8c40400937de0ecb496e34008d480e007f350f5008f9709cfbaf7a190087dc6548e3909c80087484131e0b08f5007da4b9392e549b8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107465,0x8d0f1dd9e8120b0008d16ca8dc772ade0000000000000000000894a52b33860a4d0089778513fbee980000000000000000000081d96f9fe54ef320083c938bc4127a6d0095cacbe919a617900911469579cb65be00950b5ac4a1e9b40008f36b31b5e287910093107a74f7ba4b1008d1c0e9eabbf7ae008fd1fb79abd549a00899521867eb6ca9008d10e76d245b74d008537721c494d6780083be7c79ce99de1007b123492df300c3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106872,0x89479a3aa66e1d400000000000000000000000000000000000085aa8710d4c79510000000000000000000000000000000000007f472a60fe77d53009309ab7137b5696008d4057f75cd20350091375921caccab0008b6a9f4594375db008f403e710fcb22500894eb3f885ce197008d15544cc21535e0085db5302d19eea90089463d3d7bfe3ca00813926418abb52b007f752ebdc0029e60071db85c6eba1ce6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106699,0x8f2d3e8a9dd29c200896b0edb67f7db6008d60d6331249fe500879a3e91238f970008b68400e1130fe4008574ddfaf6a5abb00892f85dee43e1550081ec9f0a131479f008542fdcde4eadfa007b94337ba91ee1b0077608a85e59f75b006b26dcfeac0ba50⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107949,0x815dce584a620e000816f0bb66caffa9008178ce9361c6115007d41d12156d5e46007d95bd018b599c5007dbf0debc01cd0a0073043736c8b5057007733ff6c16cda050077a4ac4339f9575008b4f18d80c7fab8008591dd3b01b66eb0089818cbf22582ac0083bbcfc181e11a000877b2a30083914600817f7540168a230008528a698d8de87e007dd927e7faabf170081073693dae7ebb0077e74925b31ecb8006f1dd91796776da00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109908,0x7d6280be39ce2ee007d722d2d136b39c000000000000000000079477f9a21d197300799ac3f9c342abd00000000000000000006d8802ce87aa48a00733d98ff9e7e54c00876100fedfa67400081a422169482a8100858e4983816a84d007fc613618366f0a00837ebf98f47dc99007d7c9528f3cec8a008128201decfa6480079ce20a215c1ec7007d1ac477ff27e090073f6e7a0aa80ccf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111184,0x7969aa14c269dde000000000000000000000000000000000000756aa817e5fcad800000000000000000000000000000000000069943abdd4d5e18008365cff3852d061007da7c42c1add5d000818f2b7e9d1a8ee007bc4b3b0b8e40e2007f7b497d5960973007976325dc68cf73007d2391da8790c420075b8460967b95b7007918f4fa36d8a9b006f7bae4258a603d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112163,0x7f61fcecc5796ae0079a1aa15ed78496007d86bdd8aa753030077b8a2efd53885f007b6c85929a206210075621146ff5d60100790cf0b1bb7d353007172740d6727f6a0073c91188bf99bd40065e33f3de668ab80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 17574618044635377077874135119459340869309217552507948094134638

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
