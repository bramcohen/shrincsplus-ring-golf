import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,30⟩
def factors := Factors.ofNum 4270 5170 4433

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨50,65538,0xd5d307d75116018000000000000000000000000000000000000d7304d26bbf8d19000000000000000000000000000000000000d7634f588122fd900d90f97eb9f51d1800d507ed5eb2c5c8000d96a83fd5b6a70d00d5606d128505d9a00d9e35ea4b501b4d00d5d3898d2e4c24a00db416ab855ab49a00d731effe5196a5a00dba399f99c14ca300d76f6f59ad3c8dc00dbc05b07d9f9f2500d1f86f09f7ff0f9000000000000000000000000000000000000d72223ffa80ce71000000000000000000000000000000000000d779da1a1318bb6000000000000000000000000000000000000d7b80578601d7f800d576012e2f233f800d5481efe049bcb000d5f32addd0b215700d5b60ab2ddff48800d74ca5814118c4200d72275dbfe7861b00d7b9cb994f64f2600d77beac46fd191c00d91e79199ee4bf200d7c7535ddae743900d91e8a5bef294ee00d3108cbf496f75b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨145,65538,0xd79f6ec6e40978500d756d1e4186dd3000d7c42c68894edb600d7723741593c2fc00d7d95713a35668700d7788c190c8045c00d7cc581a0eef32d00d7552964794897a00d76a3e732a8c07700d57a80c712dc03800d37aac41bd88c6d00cf9206e005ccaf2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68951,0xd5f1a637fc2177000d5f84fc1f4bdf2a00d5fcafe826b1e5500d52f98aa5ff078700d547b7b0c80323200d5557622b4855ff00cf7adb03c1f90db00d1954e66c17713a00d3053cbe15f101300db87f0a507e058b00d7571e1d26ddc7b00db6ab191d0235f100d738c16624fb02c00db385cdd14b8b2b00d5ffab0e96c4e1800d9de41d17a4d71400d55e2ed08a2359000d917000456c638b00d329175ce996c9500d382ea8a20a995b00c9941b898dd562800d5ee6a505786bc300d5f513da502337d00d5f9740082172a800d52d23b64d7551500d54542bcb587fc000d553012ea20a38f00cf6f5bb922dcebf00d18f8ec171e902b00d3025ceb6e29f8b00d913c4bf3c6ab8e00d75516a9c4f44cf00d7ffe2144f8e0cb00d736e0b6fa7a9f100d7ba0cb846e6f3700d5fc6f26f22a26c00d753af48734692200d55bb9dc77a831e00d58cabdcb79755900d326378a41cfc0d00cffc596727a258d00c97b3c7be19f780⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,76104,0xd3f12849de19b4500d3f82ea5d2840c80000000000000000000d307d81ad90fd2f00d31c0f28c568f050000000000000000000cd143ec613c500900cf0cbbe15790b8500db01d5892909d8d00d5b3f5d13186f5e00d9ae0ad0fa7fdaa00d5644322063003300d9488c90179537800d3fd0623b3cc68d00d7b75b5e84ed96700d329543756090ec00d5acae63e79ca0f00cf7508f37d65fe000cf0edc85168112700c5e34fe326007230000000000000000000d3e9c06d09e7bd500d3f0bd3667249bc0000000000000000000d302998dc99932700d316b76580d2e090000000000000000000cbfd2839a47a86700cf0103e759c2d5700d76d43dc1c68dbd00d5ae7d92fe36e3900d731c44be1b497000d55f92973f6050d00d5d48bf099148b700d3f58e2eb6451e600d53aa185a3cb25e00d323ec7475a294d00d333d112062356400cf68c643f0ec38a00cb774298320cfc300c5851f0fc27e13c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨491,81288,0xd1a0cb82b9fb5a5000000000000000000000000000000000000cf92865dba8f614000000000000000000000000000000000000c9d0aea0a18084d00d9043db6dc33e9000d3ad7951e9d5dc800d794f52d325072600d34603d94da170100d71c524739f141400d1a61b484c2b04700d55634b20c4238a00cfae75fb130a3a000d31dcf87aab1f2800cb95be7d870551800cb4987ddc4067d800c1e73a1cc3d290d000000000000000000000000000000000000d195588e922b68b000000000000000000000000000000000000cf8342ca9411966000000000000000000000000000000000000c99a0069f1619f400d572571e1963a8d00d3a4463d91d045300d5216cc4710245500d33e6b4156c9a8d00d397c4c30a9501800d19a977e29db38500d1ed7457341ad3800cf9edc0154dff4d00cf9e4174fc3593700cb775cddd3e47aa00c7cd2157787188600c183fb5f18ca03a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨425,85506,0xd33a3a6391ff8b900d15828994f61b9d00d1d1becdd31ae3a00cfeadc72ed14e1800d13246afd229f2800cf21d9d5fef8f9a00cf52490842afd8300cbff21ff170d79b00cbeb170cbc567cc00c7471d019f07f3400c507f8cfb25065400bd49c767cd37ef0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨292,89310,0xcb57e797e4f8f6d00cb62294dc5cffe100cb68e5cb9ab714900c7c359c23c0cd6500c905d061752ef4700c91a67c28b2a6667ec108a7038fd141400c3358f61bcaad8a00c39ad200d6c050100d3374fa1ee134ba00cdeef5748f9f2cb00d1b3be312403dfd00cd4e6a1c16a614f00d109b44459bd6c500cb6d7cae0b3f3c100cf079c56d84882900c92778c9c622edf00cb4041276aa82bb00c3d8cadd060a18a00c321d8d1b0caeb400b9e63b83eb4faef00cb58c0ad2d2ebb300cb6302630e05c2600cb69bee0e2ecd8e00c7c4f047f281cf300c9069ba4506970e00c91b33056664e2d7ec10d87629e73b2a00c3372afae08c72100c39c6d99faa1e9700d18fa8358ba39eb00cdeffe69be4847c00d1196513beb03eb00cd4f1f96e83272400cf58eebb9d46a5300cb6e55c3537500800cd59abc7147003d00c928440ca15d6a600c9ad7eddf34994d00c3da667629ebb2000c180c8c6127702900b9eb0da66b25a6f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨402,92103,0xc7a64146b37bd9f00c7b21edd49246590000000000000000000c51f5ebd1d5533300c54991dd65051510000000000000000000bdc51ce0f33e36900bfaeef9469ef48d00cf96bd47561d00700cb3f537ab14e90f00cf14222e806767800c9a22413749f17f00cd46d66b886a50500c7ba60539e9f95700cb41111d4e6dbb500c565ac3215c8bd700c7a576da830446700c12dc527c06386d00bf993f9c66093f200b7487e2cb30bece0000000000000000000c7a80a7fb8ac2e700c7b3ed1b6f1bead0000000000000000000c52092b7c358fa600c54ad623b3d617e0000000000000000000bdc11f9d955b6ba00bfafd989fd6393100cf05a6d69f3cd0b00cb40aa3ddf002eb00cd6573c420b3e1b00c9a3e0943c18ebc00cba8f50e0d9b5e500c7bc31fd512aa2d00c9a4b36726e818600c566facf9413b3a00c7179309c2db5f800c12e60ee0da519500bf11a7cabccab3700b733ac953eec3c7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,93280,0xc507265d9bf2dee000000000000000000000000000000000000c183a46221e3896000000000000000000000000000000000000bb85f0b8274eabe00cbf8861cf9b57f000c78a085e541b9c800cb52d54a396c41c00c5fee352155002800c98e4333e772bba00c50cd539beb2ff600c788315bfe5f72b00c1b08f0e0258c5300c5059961c953e7a00bd4b9f555af6d9b00bbff09fcbb3d0eb00b379daa8bfa2831000000000000000000000000000000000000c50de45dfab4a56000000000000000000000000000000000000c18f49b9afe9e9a000000000000000000000000000000000000bb997c8301df01f00cf1d559913192d500c793735c92de0d100cd7f4160c49383300c70588e6cfb65ea00cbc279e3657ab6800c51397d36a3370f00c9bb9c549de8d6000c1bc4fc3964636c00c727e54dab48f7a00bd56d9270d5079d00bf2104ddf6c49fe00b36f6abae0834d9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨964,93708,0xcb5bee58446816800c3f540a05e5cb6400c9d10eaa065390f00c343c526236e06800c90f596687962d600c152f195d69076b00c706e9557f0b81400bf08f6010521ead00c34eab285bba8d200b9681524afd0f6f00bb45cede4679d4400afc090c05294147⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨595,99337,0xbdb1476ca43879400bdbede042dd2b4800bdc7caa7f0b44f800bb0c7acfc8d22fc00bb35329d56ad53e00bb4c65f48f60fe900b375f82a003eef600b57ae04252cc49f00b5ef13c75bc21ec00c71a7221a68a74700c183c16cb9efa1b00c563b91150fa5a100bfd6c35ede942d300c385f215456f62000bdcddf2a6dca2bd00c160f6a45cfa85d00bb5b1ed91358ff700bd9f81812c16e5900b71b18c111dab6f00b5b35883d5c5b5600ad4f59494cc62d4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨321,100458,0xbb0e8a28795dcd300bb16242e891cdbc0000000000000000000b76421a5920f33e00b794d149effbaa80000000000000000000b12644fdda4331c00b30a193e9f923fb00c363794be5ae6f000bddecf6dda4c7db00c1bb909431aa5d500bd20781c69a25bd00bfe5413dec6126f00bb1b6f1f90b8c6000bdbf989dc30a33b00b7b53449664d9cc00bb1d75b661e6b3300b36f5cea7ab1f0200b3248c38ecd17d900a9992cc5f7fd457⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100619,0xb75c77ea42e8a9c000000000000000000000000000000000000b3ee92310be8221000000000000000000000000000000000000adf342aa7154c7500bfbdd2fcada47f100bb29bca0a4542e800bf163c05d94d0fc00b9676fbb617e38400bd31e318c9fc65e00b763c01cf045d8300bb1cc716a3cfebd00b511d245e6460b500b76dbccabce8b0d00af9b972ffb030d900af66ff6e9a8c1fb00a5ccb7ae32762e4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100863,0xbd1bbcd2a2affe200b7772aa65b0555700bb61010bd033caa00b5c3334cba0095e00b9818b256d8e74d00b3ba11b3315349a00b76016bb9a0905f00b1453e49ca56c6500b3aba2bf180e8f700ab9b975cf2c953b00ab998410646acf000a1cd7d92d1f8812⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨319,102007,0xaff4e3ff16fb0fd00b102445020c350d00b10767604672bab00ad2d324c843ab0000ad5b301a97ed73000ad7564a847254d77ea584f58b537c1f000a794c4cf3a96cd400a90a1702ecbc93100b96a5f5c661a06c00b3d7b1424aa5a5700b7bc82da00fb8fd00b316fdbe4db6de400b5dae5002b8e9a600b10ae751da8197400b3a29d38e19db9500ad8605aa3056f8f00afdcd8a951a92db00a9311403b292aaa00a7e005b6ce9d778009f52e21e2062b6b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,102946,0xad3767e543281e100ad402e633f777160000000000000000000a98d8fa277b4ad200a9c4634bdd121360000000000000000000a342a9543ef410800a51e9d3d4d35e2500b5c2aeff8d1067e00b121f92c175218200b5125d32ab6ef8100af54dbb5bf6f09800b324a3eca450f1800ad464a70f435ef500b106b24178875aa00a9e8dd5133b7d3600ad4496582398b4a00a58ca495e82f8bb00a547436d483f8c9009bb77bd29f1206e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨354,103075,0xa98f7cef9e8233c000000000000000000000000000000000000a713acae7271d47000000000000000000000000000000000000a1137a429d26fd400b319229e0add5e800ad670a39a95431500b15679fd75f04e100aba6e8982f4681700af6f2775c30368f00a997e150fb8419900ad4cf2866728bd000a73177f43f571af00a99ff136a02938c00a1bf3e8b26c8bc200a1964d8dd2b867d0097f63c33582423f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨427,103273,0xaf6417bd50864e300a9c28d40d40172c00adb0a9539bcdd6f00a9088cb4b6e7e6900abcd4f5d3298db900a5f9e960a7c46f100a99b3b0f59f84c300a36b596b592f6d700a5e86df210726b2009dc8a8ca035aab0009dd5504542b4b0e0095020423a43937d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,104328,0xa31f5e667cca28400a32851e2602d9a600a32e32dd8a20c1d009f5441093703633009f87a246f2caaa9009fa4e8d0832048a7e97ba635846adead0099c61820703cbeb009b29ba6a7f05a2800abc5496de941aa600a71aa7091330b6f00ab0fe438e7f40a600a54701e822a54bb00a91c318f142723400a3323432eda7ac400a5eb00a7d58c87a009fb77c9444420d400a313d844b73caf4009b54fc4f771a966009b196a49eb214f400917f6bc0e199af7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,105121,0x9f679494d58abbe009f71a3f972ff33b00000000000000000009bc5473ff748b97009d016a59f2278a90000000000000000000957342b90fe865f009744cc0242bca1b00a919dfa58aa70a600a35bf652fc68dbb00a7503cfdbc6c87700a190d5bc0d5276600a55fb77ecc7c937009f78a4f2e13ecbb00a3363f20136c71c009d15e2eeb336ac8009f7a6d58600112b0097bf585a08a55400097830cf41bb4c01008df6a7791ddc002⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,105106,0x9bd0c0e49a89276000000000000000000000000000000000000993cd3b321627b0000000000000000000000000000000000000933ebd77327c8ba00a560d42239e6238009fb0be20446b5fe00a3a5b45978ae6e0009df44544392294900a1bc10e0fb82280009bda6a3a101af19009f8c40b599c2a2b00995e73dea4fccd8009be907e119cb23a0093fec062145939f0093e487b223e302e008b22536a2bd01bc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105206,0xa1c13f72185fe26009d11321dae856a900a10c08080acaacf009b3b2f2b53fd592009f18fe50dbfeca9009928a7fa1cec2ca009bed86ae9b97d670095a510dcf7b0db8009922172513540fe0091096be991e128c00911a5e1a30638420087175c1fb5e1b16⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105877,0x95575a14f2c1f3700956166da7d0a9190095681bcabb6c57700919b3e424706c600091d4abf05cb4d450091f5231a3988543008b052c7d704c4dc008d1b8318f115302008d68215b1e8d403009f1b90c644212ea00995800f8b6e6385009d4f6303bff9adc0097888189e8894b1009b5a83ebb80518600956c8ccd662cf57009928b3295b12d0f009304c521df7769100954df28527da31b008d98b99bf7883e8008d3aa91237612130083a1fd0bfdde5ca⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106117,0x91b25e26b98c8e10091bdf0079aa53d500000000000000000008f15f7d5946ea44008f39376d042f446000000000000000000087bf6e82df7137500899b08f122a518e009b5d2ab36cf831f0095a72f5eb4f19ec00999cf34dda39e810093e39c5aec1e3110097adaeeecc5b94c0091c5de1a739f69800957a2bb59df2663008f504991bd8bcbf0091d03e891582e14008b13b5ed8e3f1ae0089b925eb5e247db0081188108364f804⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105532,0x8f10774c5ba58ce0000000000000000000000000000000000008b723db4408301a000000000000000000000000000000000000853d975b60142a00097a53658048d7ed0091fed896144265f0095f4ca99d38428f009125d49c69f6a48009506b4b3a794701008f160213c7ca1be0091d33d720efd114008b9945be20cd2bd008f1e343c5b6311200871fe6d9959f08300858285322282e2a0079209df6e416ae1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105437,0x93ee737d0a8ab68008f2b98b38a7825a0093257dce3ff3d1f008d57a74788d9f190091312e83c38c27c008b3f8b0eba09fc6008f078a31c1302a00087b5a96203cd1e6008b23ae067e5c33a00818d38df871e4ac007da8fa99ec3f13700718ee4644e1e4a8⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106772,0x87356875bdb4a9a0087442eab6e4978600874c8c2b4803ab1008328cfbdbef15d70083735ec14a5019d00839813a65b10a5700790399c995ff1dc007d2fa63aaf66be0007d9e6108b3a37cc00911bd569b5b5e1c008b5622bfd17fbed008f4aa10f7e8639b00897f232ed1045e3008d4ac97d9f46a230087523f57e43a071008b0932d2272fe880083af4427bedfde70085eda961307ec5e007ddfd77bb1d7c280075826fe92edaee400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108802,0x8341dc50bcdf9b800834f8b426b1077b00000000000000000007f36a388bb0c86a007f818706dc3c2520000000000000000000738715a56350deb0079391d1bd2bea01008d33a0b967f445100876fe553d4d4d47008b5f175454c9054008592ced4af3378a008956e1d3237bc88008358a2197e3d1e700870f6283a7f77ca007fafbc213bbfe7100830d7d1cc6ab1000079ef6170d74fa3c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110132,0x7f4fccdce7bf87a0000000000000000000000000000000000007b5d26ef14973f60000000000000000000000000000000000006f934630560bcc400894018d1351b70e00837cd74c8e7c4d4008768f36c07b709e00819bd127475f34b00855c22c931157c6007f5af617d940cb200831104386597027007ba3cf2e9b04d69007f0ea4e5e15539600757651fbb4e18300000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111203,0x85444c65ccbb2f5007f803fc283cf40300836966af727bc8e007d99bf04e0a414900815582efdfb413e007b4eae107f6245c007f000fcfeb520190077671d35b28752c0079bb2e7a362a43a006be21ae277bb4390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 178449039656585665254015132608967239590868859367198192980811896

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
